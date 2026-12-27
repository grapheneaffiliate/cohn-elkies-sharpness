import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith

/-!
# The entire function of squared radius

An even entire function descends through the squaring map. Two
overlapping slit planes give holomorphic charts away from zero.
At zero use continuity and the removable singularity theorem.
-/

set_option autoImplicit false
open Filter Topology

namespace Sharpness

noncomputable def descend (f : ℂ → ℂ) (z : ℂ) := f (Complex.sqrt z)

theorem square_sqrt (z : ℂ) : (Complex.sqrt z) ^ 2 = z :=
  Complex.cpow_ofNat_inv_pow z 2

theorem sqrt_norm_sq (z : ℂ) : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow, square_sqrt]

theorem sqrt_im_sq (z : ℂ) : (Complex.sqrt z).im ^ 2 = (‖z‖ - z.re) / 2 := by
  have hr := congrArg Complex.re (square_sqrt z)
  rw [sq, Complex.mul_re] at hr
  linarith only [hr, sqrt_norm_sq z, Complex.sq_norm_sub_sq_re (Complex.sqrt z)]

theorem sqrt_at_zero : ContinuousAt Complex.sqrt 0 := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, ?_⟩
  intro z hz
  rw [dist_zero_right] at hz
  rw [Complex.sqrt_zero, dist_zero_right]
  exact lt_of_not_ge (fun h => hz.not_ge (by
    rw [← sqrt_norm_sq z]
    exact pow_le_pow_left₀ hε.le h 2))

theorem descend_sq {f : ℂ → ℂ} (he : ∀ w, f (-w) = f w) (w : ℂ) :
    descend f (w ^ 2) = f w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (square_sqrt (w ^ 2)) with h | h
  · rw [descend, h]
  · rw [descend, h, he]

theorem descend_local {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (he : ∀ w, f (-w) = f w) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (descend f) z := by
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h | h
  · exact (hf _).comp z (Complex.differentiableAt_sqrt h)
  · have hdef : descend f = fun u => f (Complex.I * Complex.sqrt (-u)) := by
      funext u
      have hw := descend_sq he (Complex.I * Complex.sqrt (-u))
      rwa [mul_pow, Complex.I_sq, square_sqrt, neg_one_mul, neg_neg] at hw
    rw [hdef]
    exact (hf _).comp z (differentiableAt_const _
      |>.mul ((Complex.differentiableAt_sqrt h).comp z (differentiableAt_id.neg)))

theorem descend_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ w, f (-w) = f w) :
    Differentiable ℂ (descend f) := by
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · apply AnalyticAt.differentiableAt
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact descend_local hf he hw
    · exact (hf _).continuousAt.comp sqrt_at_zero
  · exact descend_local hf he hz

end Sharpness

#print axioms Sharpness.sqrt_im_sq
#print axioms Sharpness.descend_sq
#print axioms Sharpness.descend_entire
