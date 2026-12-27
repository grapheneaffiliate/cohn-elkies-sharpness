import BlkPair

/-! The direction is fixed at the window center and scaled for unit growth of squared radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def axis (σ : ℝ) (y : Space d) := (σ * ‖y‖^2)⁻¹ • y

def line (x e : Space d) (t : ℝ) := x + t • e

theorem axis_unit (hs : 0 < σ) (hy : 1 ≤ σ * ‖y‖) : ‖axis σ y‖ ≤ 1 := by
  have hp : 0 < ‖y‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hy) hs.le
  rw [axis,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hy hp.le]

theorem line_near (he : ‖e‖ ≤ 1) (ht : t ∈ Set.Icc (-L) L) :
    ‖line x e t - y‖ ≤ ‖x-y‖ + L := by
  rw [line,add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (abs_le.mpr ht)

theorem slope (hs : 0 < σ) (hy : 0 < ‖y‖)
    (hz : 2 * ‖z-y‖ ≤ (2-σ) * ‖y‖) : 1 ≤ 2 * ⟪z,axis σ y⟫ := by
  rw [axis,real_inner_smul_right,mul_left_comm,le_inv_mul_iff₀ (by positivity)]
  have h := (le_abs_self _).trans (abs_real_inner_le_norm (y-z) y)
  rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_rev] at h
  linarith only [h,mul_le_mul_of_nonneg_right hz hy.le]

theorem line_inc (hab : a ≤ b) (hp : 1 ≤ 2 * ⟪line x e a,e⟫) :
    b-a ≤ ‖line x e b‖^2 - ‖line x e a‖^2 := by
  have he : line x e b = line x e a + (b-a) • e := by
    simp [line,sub_smul,add_assoc]
  rw [he,norm_add_sq_real,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hab),sq_nonneg ‖(b-a) • e‖]

theorem line_rise (hs : 0 < σ) (hy : 0 < ‖y‖) (he : ‖axis σ y‖ ≤ 1)
    (hx : 2*(‖x-y‖+L) ≤ (2-σ)*‖y‖) :
    Rise (fun t => ‖line x (axis σ y) t‖^2) (-L) L := by
  refine ⟨by unfold line;fun_prop,?_⟩
  intro a b ha hab hb
  exact line_inc hab (slope hs hy ((mul_le_mul_of_nonneg_left
    (line_near he ⟨ha,hab.trans hb⟩) (by norm_num : (0:ℝ) ≤ 2)).trans hx))


#print axioms axis_unit
#print axioms slope
#print axioms line_rise
end Sharpness.Packing.Window
