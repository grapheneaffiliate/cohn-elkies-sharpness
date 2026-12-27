import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Growth forced by positive real zeros

Multiplication by the reflected linear factor after removing a zero keeps
the boundary norm in an exact proportion. The resulting estimate allows
an arbitrary positive outer radius multiplier.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric
open scoped ComplexConjugate
namespace Sharpness.Packing

private theorem reflected_norm {z : ℂ} {T : ℝ} (hz : ‖z‖ = T) (a : ℝ) :
    ‖(T : ℂ)^2 - z * a‖ = T * ‖z - a‖ := by
  have he : (T : ℂ)^2 - z * a = z * conj (z - (a : ℂ)) := by
    rw [map_sub,Complex.conj_ofReal,mul_sub,Complex.mul_conj',hz]
  rw [he,norm_mul,Complex.norm_conj,hz]

theorem zero_bound_factor {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {R M k : ℝ} (hR : 0 < R) (hk : 0 < k)
    (hb : ∀ z : ℂ, ‖z‖ = k*R → ‖F z‖ ≤ M)
    (A : Finset ℝ) (ha : ∀ a ∈ A, 0 < a ∧ a ≤ R ∧ F (a : ℂ) = 0) :
    ‖F 0‖ * k^A.card ≤ M := by
  classical
  induction A using Finset.induction_on generalizing F M with
  | empty =>
    rw [Finset.card_empty,pow_zero,mul_one]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := k*R)) hF.diffContOnCl ?_
      (subset_closure (mem_ball_self (mul_pos hk hR)))
    intro z hz
    apply hb
    simpa only [mem_sphere,dist_zero_right] using frontier_ball_subset_sphere hz
  | @insert a A hnot ih =>
    obtain ⟨ha₀,haR,hroot⟩ := ha a (Finset.mem_insert_self _ _)
    let T := k*R
    have hT : 0 < T := mul_pos hk hR
    let D := dslope F (a:ℂ)
    let G : ℂ → ℂ := fun z => ((T : ℂ)^2 - z * a) * D z
    have hD : Differentiable ℂ D :=
      fun z => ((hF.analyticAt z).dslope (a:ℂ)).differentiableAt
    have hG : Differentiable ℂ G := by
      unfold G
      fun_prop
    have hmul (z : ℂ) : (z - a) * D z = F z :=
      sub_smul_dslope_of_zero hroot z
    have hnorm (z : ℂ) : ‖F z‖ = ‖z-a‖ * ‖D z‖ := by
      rw [← hmul z,norm_mul]
    have hbound (z : ℂ) (hz : ‖z‖ = k*R) : ‖G z‖ ≤ T*M := by
      change ‖z‖ = T at hz
      rw [show G z = ((T : ℂ)^2 - z * a) * D z from rfl,norm_mul,
        reflected_norm hz,mul_assoc,← hnorm]
      exact mul_le_mul_of_nonneg_left (hb z hz) hT.le
    have hzeros (b : ℝ) (hb' : b ∈ A) : 0 < b ∧ b ≤ R ∧ G (b : ℂ) = 0 := by
      obtain ⟨hb₀,hbR,hbF⟩ := ha b (Finset.mem_insert_of_mem hb')
      have hne : (b:ℂ) ≠ a := by
        exact_mod_cast (show b ≠ a from fun he => hnot (he ▸ hb'))
      have hd : D b = 0 := (mul_eq_zero.mp ((hmul b).trans hbF)).resolve_left (sub_ne_zero.mpr hne)
      exact ⟨hb₀,hbR,by simp only [G,hd,mul_zero]⟩
    have h0 : ‖F 0‖ = a * ‖D 0‖ := by
      rw [hnorm,zero_sub,norm_neg,Complex.norm_real,Real.norm_of_nonneg ha₀.le]
    have hg0 : ‖G 0‖ = T^2 * ‖D 0‖ := by
      simp only [G,zero_mul,sub_zero,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hT.le]
    rw [Finset.card_insert_of_notMem hnot,pow_succ]
    apply (mul_le_mul_iff_right₀ hT).mp
    refine le_trans ?_ (ih hG hbound hzeros)
    rw [h0,hg0]
    calc
      _ ≤ T * (R * ‖D 0‖ * (k^A.card * k)) := by gcongr
      _ = _ := by unfold T; ring

theorem zero_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {R M : ℝ} (hR : 0 < R)
    (hb : ∀ z : ℂ, ‖z‖ = 3*R → ‖F z‖ ≤ M)
    (A : Finset ℝ) (ha : ∀ a ∈ A, 0 < a ∧ a ≤ R ∧ F (a : ℂ) = 0) :
    ‖F 0‖ * 2^A.card ≤ M := by
  refine le_trans ?_ (zero_bound_factor hF hR (by norm_num : (0:ℝ) < 3) hb A ha)
  gcongr
  norm_num

/-- A nonzero test with a zero exactly at the inner endpoint. Replacing the
factor three by five would already be false for this linear polynomial. -/
theorem zero_bound_witness :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 1 = 0 ∧ ‖F 0‖ = 1 ∧
      (∀ z : ℂ, ‖z‖ = 3 → ‖F z‖ ≤ 4) ∧
      ‖F 0‖ * 3^({1} : Finset ℝ).card ≤ 4 ∧
      ¬ ‖F 0‖ * 5^({1} : Finset ℝ).card ≤ 4 := by
  let F : ℂ → ℂ := fun z => 1-z
  have hf : Differentiable ℂ F := by unfold F; fun_prop
  have hb (z : ℂ) (hz : ‖z‖ = 3) : ‖F z‖ ≤ 4 := by
    exact (norm_sub_le (1:ℂ) z).trans (by norm_num [hz])
  refine ⟨F,hf,by simp [F],by simp [F],hb,?_,by norm_num [F]⟩
  apply zero_bound_factor hf (R:=1) one_pos (by norm_num)
  · simpa using hb
  · simp [F]

#print axioms zero_bound_witness
#print axioms zero_bound_factor
#print axioms zero_bound
end Sharpness.Packing
