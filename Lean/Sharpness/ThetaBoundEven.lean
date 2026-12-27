import Sharpness.ThetaBound

/-!
# A parity-preserving majorant for the even coefficients of theta powers

For nonnegative U and W with opposite parity, compare (U+W)^(2n) at
even indices with 2^n (U²+3W²)^n. Tracking the odd part multiplied by
2UW closes the induction. The numerical envelope is then 1920^n.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Sharpness.ThetaBound
open Finset PowerSeries
local notation "P" => PowerSeries ℝ

variable {F G U W : P}

def Nonneg (F : P) := ∀ j, 0 ≤ F.coeff j

theorem Nonneg.add (hf : Nonneg F) (hg : Nonneg G) : Nonneg (F+G) := by
  intro j
  rw [map_add]
  exact add_nonneg (hf j) (hg j)

theorem Nonneg.mul (hf : Nonneg F) (hg : Nonneg G) : Nonneg (F*G) := by
  intro j
  rw [coeff_mul]
  exact sum_nonneg fun i _ => mul_nonneg (hf i.1) (hg i.2)

theorem nonneg_nat (n : ℕ) : Nonneg (n:P) := by
  intro j
  rw [← mul_one (n:P),coeff_natCast_mul,coeff_one]
  split <;> positivity

theorem Nonneg.pow (hf : Nonneg F) (n : ℕ) : Nonneg (F^n) := by
  induction n with
  | zero => simpa using nonneg_nat 1
  | succ n ih => rw [pow_succ]; exact ih.mul hf

private theorem paired (hu : Nonneg U) (hw : Nonneg W) (n : ℕ) :
    let E := U^2 + 3*W^2
    let M := (2*E)^n
    let X := (U+W)^(2*n)
    let Y := (U-W)^(2*n)
    Nonneg (2*M-(X+Y)) ∧ Nonneg (2*E*M-2*U*W*(X-Y)) := by
  let E := U^2 + 3*W^2
  let D := U^2 + W^2
  let T := 2*U*W
  have hE : Nonneg E := (hu.pow 2).add ((nonneg_nat 3).mul (hw.pow 2))
  have hD : Nonneg D := (hu.pow 2).add (hw.pow 2)
  have hT : Nonneg T := ((nonneg_nat 2).mul hu).mul hw
  induction n with
  | zero =>
    dsimp only
    norm_num
    exact ⟨fun _ => by simp, (nonneg_nat 2).mul hE⟩
  | succ n ih =>
    let M := (2*E)^n
    let X := (U+W)^(2*n)
    let Y := (U-W)^(2*n)
    have hM : Nonneg M := ((nonneg_nat 2).mul hE).pow n
    have h₁ : Nonneg (2*M-(X+Y)) := ih.1
    have h₂ : Nonneg (2*E*M-T*(X-Y)) := ih.2
    have h₃ : Nonneg (U^4 + 4*U^2*W^2 + 15*W^4) :=
      ((hu.pow 4).add (((nonneg_nat 4).mul (hu.pow 2)).mul (hw.pow 2))).add
        ((nonneg_nat 15).mul (hw.pow 4))
    change Nonneg (2*(2*E)^(n+1)-((U+W)^(2*(n+1))+(U-W)^(2*(n+1)))) ∧
      Nonneg (2*E*(2*E)^(n+1)-T*((U+W)^(2*(n+1))-(U-W)^(2*(n+1))))
    rw [pow_succ, Nat.mul_succ, pow_add, pow_add]
    constructor
    · convert ((hD.mul h₁).add h₂).add (((nonneg_nat 4).mul (hw.pow 2)).mul hM) using 1
      unfold D T M X Y E
      ring
    · convert (((hT.pow 2).mul h₁).add (hD.mul h₂)).add
        (((nonneg_nat 2).mul h₃).mul hM) using 1
      unfold D T M X Y E
      ring

theorem even_domination (hu : Nonneg U) (hw : Nonneg W)
    (hpar : rescale (-1) (U+W) = U-W) (n j : ℕ) :
    ((U+W)^(2*n)).coeff (2*j) ≤ 2^n * ((U^2+3*W^2)^n).coeff (2*j) := by
  have hs : ((U-W)^(2*n)).coeff (2*j) = ((U+W)^(2*n)).coeff (2*j) := by
    rw [← hpar,← map_pow,coeff_rescale,pow_mul]
    norm_num
  have hb := (paired hu hw n).1 (2*j)
  rw [map_sub,map_add,hs,coeff_ofNat_mul, mul_pow,
    show (2:P)^n = ((2^n:ℕ):P) by simp, coeff_natCast_mul] at hb
  push_cast at hb
  linarith only [hb]

/-- F is G with q replaced by q². -/
def EvenLift (F G : P) : Prop :=
  (∀ i, F.coeff (2*i) = G.coeff i) ∧ (∀ i, F.coeff (2*i+1) = 0)

theorem EvenLift.mul {F' G' : P} (h : EvenLift F G) (h' : EvenLift F' G') :
    EvenLift (F*F') (G*G') := by
  constructor
  · intro j
    rw [coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hs : (range (j+1)).image (fun i => 2*i) ⊆ range (2*j+1) := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      rw [mem_range] at hi ⊢
      omega
    rw [← sum_subset hs, sum_image (by intro i _ k _ he; dsimp at he; omega)]
    · refine sum_congr rfl ?_
      intro i _
      rw [← Nat.mul_sub, h.1, h'.1]
    · intro i hi hi'
      have hi'' := mem_range.mp hi
      have hi₁ : i = 2*(i/2)+1 := by
        by_contra hne
        exact hi' (mem_image.mpr ⟨i/2,mem_range.mpr (by omega),by omega⟩)
      rw [hi₁,h.2,zero_mul]
  · intro j
    rw [coeff_mul]
    refine sum_eq_zero ?_
    rintro ⟨a,b⟩ hab
    have hs : a+b = 2*j+1 := mem_antidiagonal.mp hab
    change F.coeff a * F'.coeff b = 0
    rcases (show a = 2*(a/2)+1 ∨ b = 2*(b/2)+1 by omega) with ha|hb
    · rw [ha,h.2,zero_mul]
    · rw [hb,h'.2,mul_zero]

theorem EvenLift.pow (h : EvenLift F G) (n : ℕ) : EvenLift (F^n) (G^n) := by
  induction n with
  | zero => simp [EvenLift,coeff_one]
  | succ _ ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem theta_even_bound (hu : Nonneg U) (hw : Nonneg W)
    (hpar : rescale (-1) (U+W) = U-W) (h4 : EvenLift (U^2+3*W^2) e4)
    {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    ((U+W)^(2*n)).coeff (2*j) ≤ 1920^n * (j:ℝ)^(4*n-1) := by
  have h := even_domination hu hw hpar n j
  rw [(h4.pow n).1] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (e4_power hn hj)) (by positivity)).trans_eq ?_)
  rw [← mul_assoc, ← mul_pow]
  norm_num

#print axioms even_domination
#print axioms EvenLift.mul
#print axioms EvenLift.pow
#print axioms theta_even_bound
end Sharpness.ThetaBound
