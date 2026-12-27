import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The angular mean in the sharp sector estimate
-/

set_option autoImplicit false
open Metric Real MeasureTheory Set

namespace Sharpness

theorem abs_sin_integral : (∫ t in (0:ℝ)..2 * π, |Real.sin t|) = 4 := by
  have hc := Real.continuous_sin.abs
  have h₁ : (∫ t in (0:ℝ)..π, |Real.sin t|) = ∫ t in (0:ℝ)..π, Real.sin t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le Real.pi_pos.le] at ht
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  have h₂ : (∫ t in π..2 * π, |Real.sin t|) = ∫ t in π..2 * π, -Real.sin t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos] : π ≤ 2 * π)] at ht
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.1)
      (by linarith only [ht.2] : t - π ≤ π)
    rw [Real.sin_sub_pi] at h
    exact abs_of_nonpos (neg_nonneg.mp h)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), h₁, h₂,
    intervalIntegral.integral_neg, integral_sin, integral_sin, Real.cos_zero,
    Real.cos_pi, Real.cos_two_pi]
  norm_num

theorem circle_average_im (x : ℝ) {R : ℝ} (hR : 0 < R) :
    Real.circleAverage (fun z : ℂ => |z.im|) x R = 2 * R / π := by
  have he (t : ℝ) : |(circleMap x R t).im| = R * |Real.sin t| := by
    simp [circleMap, Complex.exp_im, Complex.mul_im, abs_mul, abs_of_pos hR]
  rw [Real.circleAverage_def]
  simp only [he]
  rw [intervalIntegral.integral_const_mul, abs_sin_integral, smul_eq_mul]
  ring

theorem circle_average_model (x b M : ℝ) {R : ℝ} (hR : 0 < R) :
    Real.circleAverage (fun z : ℂ => Real.log M + b * |z.im|) x R =
      Real.log M + 2 * b * R / π := by
  have hi : CircleIntegrable (fun z : ℂ => b * |z.im|) x R :=
    (continuous_const.mul Complex.continuous_im.abs).continuousOn.circleIntegrable'
  rw [Real.circleAverage_fun_add (circleIntegrable_const _ _ _) hi, Real.circleAverage_const]
  change Real.log M + Real.circleAverage (fun z : ℂ => b • |z.im|) x R = _
  rw [Real.circleAverage_fun_smul, circle_average_im x hR, smul_eq_mul]
  ring

end Sharpness

#print axioms Sharpness.abs_sin_integral
#print axioms Sharpness.circle_average_im
#print axioms Sharpness.circle_average_model
