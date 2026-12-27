import LowCosTable
import LowSupport
import LowEval

/-! The packed lower margin absorbs all phase approximation errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Sharpness.Packing.Li.Pack
open Finset Real
variable {m n w q W D A d : ℕ}

theorem prod_close (s : Finset (Fin d)) {L : ℝ} (hl : 0 < L)
    (f g : Fin d → ℝ) (hf : ∀ i, |f i| ≤ L) (hg : ∀ i, |g i| ≤ L)
    (hc : ∀ i, |f i - g i| ≤ 2) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ 2*s.card*L^(s.card-1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hv : |∏ j ∈ s, g j| ≤ L^s.card := by
      rw [abs_prod]
      simpa using prod_le_prod₀ (s:=s) (g:=fun _ => L) (fun x _ => abs_nonneg (g x))
        (fun j _ => hg j)
    have he : L*|∏ j ∈ s, f j - ∏ j ∈ s, g j| ≤ 2*s.card*L^s.card := by
      by_cases hn : s.card=0
      · simp [card_eq_zero.mp hn]
      · apply (mul_le_mul_of_nonneg_left ih hl.le).trans
        rw [show L^s.card = L^(s.card-1)*L by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
        exact le_of_eq (by ring)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    apply (abs_sub_le _ (f i * ∏ j ∈ s, g j) _).trans
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
    linarith only [he,mul_le_mul_of_nonneg_right (hf i) (abs_nonneg
      ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)),mul_le_mul (hc i) hv (abs_nonneg _) (by norm_num)]

theorem approx_sum (hd : 0 < D) (F : Grid n d → ℕ) (hf : ∀ x, F x < W)
    (f g : Grid n d → Fin d → ℝ)
    (h : ∀ x i, |f x i| ≤ D ∧ |f x i - D * g x i| ≤ 2 ∧ |g x i| ≤ 1) :
    |(∑ x, F x * ∏ i, f x i) - (D:ℝ)^d * ∑ x, F x * ∏ i, g x i| ≤
      margins n d W D := by
  rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul univ _ ((W:ℝ)*(2*d*D^(d-1))) ?_).trans
  · simp only [card_univ,Grid,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,margins]
    push_cast
    exact le_of_eq (by ring)
  intro x _
  have h' (i) : |(D:ℝ) * g x i| ≤ D := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ D)]
    simpa using mul_le_mul_of_nonneg_left (h x i).2.2 (Nat.cast_nonneg D : (0:ℝ) ≤ D)
  have hp := prod_close univ (show (0:ℝ) < D by positivity) (f x) (fun i => D*g x i)
    (fun i => (h x i).1) h' (fun i => (h x i).2.1)
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hp
  rw [mul_left_comm ((D:ℝ)^d),← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (by exact_mod_cast (hf x).le) hp (abs_nonneg _) (by positivity)

theorem nonneg {Q : List ℤ} {F : Grid n d → ℕ} (hm : 0 < m) (hn : m/2 < n)
    (hd : 0 < D) (hd' : D ≤ 2^52) (hQ : tableOk m D Q = true)
    (hf : ∀ x, F x < W)
    (he : ∀ y : Grid n d, (margins n d W D:ℤ) ≤ iter (cmat m Q) (fun x => (F x:ℤ)) d y)
    (k : Fin d → Fin m) :
    0 ≤ ∑ x, (F x:ℝ) * ∏ i, Real.cos (phaseVal m ((k i).val*(x i).val)) := by
  let y : Grid n d := fun i => ⟨mirror m (k i),Nat.lt_of_le_of_lt (mirror_le m _) hn⟩
  let f (x : Grid n d) (i : Fin d) := (cmat m Q (y i) (x i) : ℝ)
  let g (x : Grid n d) (i : Fin d) := Real.cos (phaseVal m ((k i).val*(x i).val))
  have hh : ∀ x i, |f x i| ≤ D ∧ |f x i - D * g x i| ≤ 2 ∧ |g x i| ≤ 1 := by
    intro x i
    obtain ⟨hu,hv⟩ := table_spec hm hd' hQ (mirror m (k i)) (x i)
    rw [mirror_cos hm] at hv
    exact ⟨by unfold f y; exact_mod_cast hu,hv,Real.abs_cos_le_one _⟩
  have hu : (margins n d W D : ℝ) ≤ ∑ x, F x * ∏ i, f x i := by
    have h := he y
    rw [transform_sum] at h
    unfold f
    exact_mod_cast h
  have ha := (abs_le.mp (approx_sum hd F hf f g hh)).2
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < (D:ℝ)^d by positivity)
  change 0 ≤ (D:ℝ)^d * ∑ x, (F x:ℝ) * ∏ i, g x i
  linarith only [ha,hu]

#print axioms prod_close
#print axioms approx_sum
#print axioms nonneg
end Sharpness.Packing.Li.Pack
