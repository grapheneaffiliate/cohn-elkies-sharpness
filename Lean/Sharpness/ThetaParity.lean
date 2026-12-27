import Sharpness.AsymRows
import Sharpness.ThetaBoundEven

/-!
# Parity and the even binomial envelope of shell rows

For U supported at even powers and V at odd powers, a term in
U^(h-i)V^i has degree at least i and is congruent to i modulo two.
The even binomial row evaluates exactly to the coefficients of
(U²+3V²)^n at h=2n.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Sharpness.ThetaParity
open Finset PowerSeries ThetaBound Packing.Asym
local notation "S" => PowerSeries ℝ

variable {U V F G : S} {h m n p r : ℕ}

def rows (h : ℕ) (U V : S) (i j : ℕ) : ℝ :=
  (U^(h-i)*V^i).coeff j

def E (n i : ℕ) : ℝ :=
  if Even i then (n.choose (i/2):ℝ)*3^(i/2) else 0

private def Supported (F : S) (p : ℕ) : Prop :=
  ∀ j, j < p ∨ p % 2 ≠ j % 2 → F.coeff j = 0

private theorem Supported.mul (hf : Supported F p) (hg : Supported G r) :
    Supported (F*G) (p+r) := by
  intro j hj
  rw [coeff_mul]
  refine sum_eq_zero ?_
  rintro ⟨a,b⟩ hab
  have hs : a+b = j := mem_antidiagonal.mp hab
  change F.coeff a * G.coeff b = 0
  by_cases ha : a < p ∨ p % 2 ≠ a % 2
  · rw [hf a ha,zero_mul]
  rw [hg b (by omega),mul_zero]

private theorem Supported.pow (hf : Supported F p) (k : ℕ) : Supported (F^k) (k*p) := by
  induction k with
  | zero =>
    intro j hj
    rw [pow_zero,coeff_one,ite_eq_right (by omega)]
  | succ k ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hf

theorem shell_rows (h : ℕ) (hu : Nonneg U) (hv : Nonneg V)
    (heu : ∀ j, U.coeff (2*j+1) = 0) (hov : ∀ j, V.coeff (2*j) = 0) :
    ShellRows h (rows h U V) := by
  have su : Supported U 0 := by
    intro j hj
    exact (congrArg (fun t => U.coeff t) (show j = 2*(j/2)+1 by omega)).trans (heu _)
  have sv : Supported V 1 := by
    intro j hj
    exact (congrArg (fun t => V.coeff t) (show j = 2*(j/2) by omega)).trans (hov _)
  have hs (i : ℕ) : Supported (U^(h-i)*V^i) i := by
    simpa using (su.pow (h-i)).mul (sv.pow i)
  exact ⟨fun i _ => (hu.pow (h-i)).mul (hv.pow i),
    fun i _ j hj => hs i j (.inl hj),fun i _ j hj => hs i j (.inr hj)⟩

theorem shell_rows_of_rescale (h : ℕ) (hu : Nonneg U) (hv : Nonneg V)
    (hs : rescale (-1) (U+V) = U-V) : ShellRows h (rows h U V) := by
  apply shell_rows h hu hv
  · intro j
    have hc := congrArg (coeff (2*j+1)) hs
    rw [coeff_rescale,map_add,map_sub,pow_succ,pow_mul] at hc
    norm_num at hc
    linarith only [hc]
  · intro j
    have hc := congrArg (coeff (2*j)) hs
    rw [coeff_rescale,map_add,map_sub,pow_mul] at hc
    norm_num at hc
    linarith only [hc]

theorem evaluate_binomial (U V : S) (n j : ℕ) :
    evaluate (2*n) (rows (2*n) U V) (E n) j = ((U^2+3*V^2)^n).coeff j := by
  have hs : (range (n+1)).image (fun i => 2*i) ⊆ range (2*n+1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    rw [mem_range] at hi ⊢
    omega
  rw [evaluate,← sum_subset hs, sum_image (by intro i _ k _ he; dsimp at he; omega)]
  · rw [add_comm (U^2),add_pow,map_sum]
    apply sum_congr rfl
    intro i _
    have he : Even (2*i) := ⟨i,by omega⟩
    rw [E,ite_eq_left he,show (2*i)/2 = i by omega,rows,← Nat.mul_sub]
    have ht : (3*V^2)^i * (U^2)^(n-i) * (n.choose i:S) =
        ((n.choose i * 3^i:ℕ):S) * (U^(2*(n-i))*V^(2*i)) := by
      rw [mul_pow,← pow_mul,← pow_mul]
      push_cast
      ring
    rw [ht,coeff_natCast_mul]
    push_cast
    rfl
  · intro i hi hi'
    have hu := mem_range.mp hi
    have he : ¬ Even i := by
      rintro ⟨k,hk⟩
      exact hi' (mem_image.mpr ⟨k,mem_range.mpr (by omega),by omega⟩)
    rw [E,ite_eq_right he,zero_mul]

theorem evaluate_lift (hl : EvenLift (U^2+3*V^2) F) (n j : ℕ) :
    evaluate (2*n) (rows (2*n) U V) (E n) (2*j) = (F^n).coeff j :=
  (evaluate_binomial U V n _).trans ((hl.pow n).1 j)

theorem evaluate_e4 (hl : EvenLift (U^2+3*V^2) e4) (n j : ℕ) :
    evaluate (2*n) (rows (2*n) U V) (E n) (2*j) = (e4^n).coeff j :=
  evaluate_lift hl n j

theorem evaluate_upper (hl : EvenLift (U^2+3*V^2) e4) (hn : 0 < n)
    {j : ℕ} (hj : 0 < j) :
    evaluate (2*n) (rows (2*n) U V) (E n) (2*j) ≤ 960^n * (j:ℝ)^(4*n-1) := by
  rw [evaluate_e4 hl]
  exact (le_abs_self _).trans (e4_power hn hj)

theorem baseline {P : ℕ → ℝ} {c : ℝ}
    (hl : EvenLift (U^2+3*V^2) e4) (hn : 0 < n) (hm : 0 < m)
    (hz : P 0 = 1) (hg : ∀ j : ℕ, 0 < j → j < 2*m → P j = 0)
    (ho : ∀ j : ℕ, j % 2 = 1 → P j = 0)
    (hp : ∀ j : ℕ, m ≤ j → c * (j:ℝ)^(4*n-1) ≤ P (2*j)) :
    Baseline m (2*n) (rows (2*n) U V) P (E n) c (960^n) := by
  refine ⟨hm,hz,hg,ho,?_,?_⟩
  · intro j hj
    rw [show 2*(2*n)-1 = 4*n-1 by omega]
    exact hp j hj
  · intro j hj
    rw [show 2*(2*n)-1 = 4*n-1 by omega]
    exact evaluate_upper hl hn (hm.trans_le hj)

#print axioms shell_rows
#print axioms shell_rows_of_rescale
#print axioms evaluate_binomial
#print axioms evaluate_lift
#print axioms evaluate_e4
#print axioms evaluate_upper
#print axioms baseline

end Sharpness.ThetaParity
