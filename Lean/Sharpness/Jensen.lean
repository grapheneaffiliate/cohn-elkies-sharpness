import Sharpness.Zeros
import Sharpness.Mean
import Mathlib.Analysis.Complex.JensenFormula

/-!
# Jensen's formula with a directional majorant

The lower bound is obtained from actual zeros in subdisks.
The upper bound uses the circle mean, retaining 2/π.
-/

set_option autoImplicit false
open Function MeromorphicOn Metric Real Set MeasureTheory

namespace Sharpness

theorem jensen_lower {T : ℂ → ℂ} (hf : Differentiable ℂ T)
    {x : ℂ} (hx : T x ≠ 0) {a γ L R : ℝ} (hL : 0 < L) (hγ : 0 < γ)
    (hγa : γ < a) (hLR : L ≤ R)
    (count : ∀ r, L ≤ r → r ≤ R → 2 * a * r ≤ ∑ᶠ z, mass T x r z) :
    Real.log ‖T x‖ + 2 * γ * (R - L) ≤ Real.circleAverage (fun z => Real.log ‖T z‖) x R := by
  have h := jSum_lower (mass_disk hf hx) hL hγ hγa hLR count
  rw [(analytic_on hf (closedBall x |R|)).circleAverage_log_norm hx, add_comm]
  exact add_le_add_left h _

theorem jensen_upper {T : ℂ → ℂ} (hf : Differentiable ℂ T)
    {x R M b : ℝ} (hR : 0 < R) (hM : 1 ≤ M) (hb : 0 ≤ b)
    (bound : ∀ z : ℂ, dist z (x : ℂ) ≤ R → ‖T z‖ ≤ M * Real.exp (b * |z.im|)) :
    Real.circleAverage (fun z => Real.log ‖T z‖) x R ≤ Real.log M + 2 * b * R / π := by
  rw [← circle_average_model x b M hR]
  have ha := analytic_on hf (closedBall (x : ℂ) |R|)
  have hi : CircleIntegrable (fun z : ℂ => Real.log M + b * |z.im|) x R :=
    (continuous_const.add (continuous_const.mul Complex.continuous_im.abs)).continuousOn.circleIntegrable'
  refine Real.circleAverage_mono
    (ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm hi ?_
  intro z hz
  rcases eq_zero_or_norm_pos (T z) with h | h
  · rw [h, norm_zero, Real.log_zero]
    exact add_nonneg (Real.log_nonneg hM) (mul_nonneg hb (abs_nonneg _))
  · have hdist : dist z (x : ℂ) ≤ R := by
      rw [mem_sphere, abs_of_pos hR] at hz
      exact hz.le
    have hlog := Real.log_le_log h (bound _ hdist)
    rwa [Real.log_mul (zero_lt_one.trans_le hM).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog

theorem jensen_disk {T : ℂ → ℂ} (hf : Differentiable ℂ T)
    {x R M b a γ L : ℝ} (hx : T x ≠ 0) (hM : 1 ≤ M) (hb : 0 ≤ b)
    (hL : 0 < L) (hγ : 0 < γ) (hγa : γ < a) (hLR : L ≤ R)
    (count : ∀ r, L ≤ r → r ≤ R → 2 * a * r ≤ ∑ᶠ z, mass T x r z)
    (bound : ∀ z : ℂ, dist z (x : ℂ) ≤ R → ‖T z‖ ≤ M * Real.exp (b * |z.im|)) :
    Real.log ‖T x‖ + 2 * γ * (R - L) ≤ Real.log M + 2 * b * R / π :=
  (jensen_lower hf hx hL hγ hγa hLR count).trans
    (jensen_upper hf (hL.trans_le hLR) hM hb bound)

end Sharpness

#print axioms Sharpness.jensen_lower
#print axioms Sharpness.jensen_upper
#print axioms Sharpness.jensen_disk
