import Sharpness.Squared
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integrable majorant along a complex Fourier line

The normalization uses exp(-2πi⟪v,w⟫). The bound permits a positive
loss k-l as small as desired, which is essential for the sharp rate.
-/

set_option autoImplicit false
open Filter Real MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform

namespace Sharpness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def GaussianDecay (f : V → ℂ) (k : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ v : V, ‖f v‖ ≤ D * Real.exp (-k * ‖v‖ ^ 2)

noncomputable def phase (e v : V) : ℂ := ((-2 * π * ⟪v, e⟫ : ℝ) : ℂ) * Complex.I

noncomputable def integrand (f : V → ℂ) (e : V) (z : ℂ) (v : V) :=
  Complex.exp (phase e v * z) * f v

theorem phase_norm {e : V} (he : ‖e‖ = 1) (v : V) : ‖phase e v‖ ≤ 2 * π * ‖v‖ := by
  have hv := abs_real_inner_le_norm v e
  rw [he, mul_one] at hv
  rw [phase, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem phase_bound {e : V} (he : ‖e‖ = 1) (v : V) (z : ℂ) :
    (phase e v * z).re ≤ 2 * π * |z.im| * ‖v‖ := by
  have hreal : (phase e v).re = 0 := by simp [phase]
  rw [Complex.mul_re, hreal, zero_mul, zero_sub]
  refine le_trans (neg_le_abs _) ?_
  rw [abs_mul, mul_right_comm (2 * π)]
  exact mul_le_mul_of_nonneg_right
    ((Complex.abs_im_le_norm _).trans (phase_norm he v)) (abs_nonneg _)

theorem complete_square (k r y : ℝ) {l : ℝ} (hl : 0 < l) :
    2 * π * y * r - k * r ^ 2 ≤ π ^ 2 * y ^ 2 / l + -(k-l) * r ^ 2 := by
  have h : 0 ≤ (l * r - π * y) ^ 2 / l := div_nonneg (sq_nonneg _) hl.le
  have he : (l * r - π * y) ^ 2 / l =
      π ^ 2 * y ^ 2 / l + -(k-l) * r ^ 2 - (2 * π * y * r - k * r ^ 2) := by
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ h)

theorem integrand_bound {f : V → ℂ} {e : V} {D k l : ℝ} (he : ‖e‖ = 1)
    (hd : 1 ≤ D) (hb : ∀ v : V, ‖f v‖ ≤ D * Real.exp (-k * ‖v‖ ^ 2)) (hl : 0 < l)
    (z : ℂ) (v : V) :
    ‖integrand f e z v‖ ≤ (D * Real.exp (π ^ 2 * z.im ^ 2 / l)) *
      Real.exp (-(k-l) * ‖v‖ ^ 2) := by
  rw [integrand, norm_mul, Complex.norm_exp, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right (hb v) (Real.exp_pos _).le) ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hd)
  apply Real.exp_le_exp.mpr
  have h := complete_square k ‖v‖ |z.im| hl
  rw [sq_abs] at h
  linarith only [h, phase_bound he v z]

theorem derivative_bound {f : V → ℂ} {e : V} {D k l : ℝ} (he : ‖e‖ = 1)
    (hd : 1 ≤ D) (hb : ∀ v : V, ‖f v‖ ≤ D * Real.exp (-k * ‖v‖ ^ 2)) (hl : 0 < l)
    {w z : ℂ} (hz : z ∈ Metric.ball w 1) (v : V) :
    ‖integrand f e z v * phase e v‖ ≤
      (D * Real.exp (π ^ 2 * (‖w‖ + 2) ^ 2 / l)) *
      Real.exp (-(k-l) * ‖v‖ ^ 2) := by
  have hv := norm_nonneg v
  have hz' : |z.im| ≤ ‖w‖ + 1 := by
    apply (Complex.abs_im_le_norm _).trans
    have h := dist_triangle z w 0
    rw [dist_zero_right, dist_zero_right] at h
    linarith only [h, show dist z w < 1 from hz]
  have hphase : ‖phase e v‖ ≤ Real.exp (2 * π * ‖v‖) := by
    apply (phase_norm he v).trans
    linarith only [Real.add_one_le_exp (2 * π * ‖v‖)]
  have hp : (phase e v * z).re + 2 * π * ‖v‖ ≤ 2 * π * (‖w‖ + 2) * ‖v‖ := by
    have h1 : 2 * π * |z.im| + 2 * π ≤ 2 * π * (‖w‖ + 2) := by
      linarith only [mul_le_mul_of_nonneg_left hz' Real.pi_pos.le]
    linarith only [phase_bound he v z, mul_le_mul_of_nonneg_right h1 hv]
  have hd0 := zero_le_one.trans hd
  rw [norm_mul, integrand, norm_mul, Complex.norm_exp]
  calc
    _ ≤ Real.exp (phase e v * z).re * (D * Real.exp (-k * ‖v‖ ^ 2)) *
        Real.exp (2 * π * ‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hb v) (Real.exp_pos _).le)
        hphase (norm_nonneg _) (by positivity)
    _ = D * Real.exp ((phase e v * z).re + 2 * π * ‖v‖ - k * ‖v‖ ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, neg_mul]
      ring
    _ ≤ _ := by
      rw [mul_assoc D, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      linarith only [hp, complete_square k ‖v‖ (‖w‖ + 2) hl]

end Sharpness

#print axioms Sharpness.phase_bound
#print axioms Sharpness.complete_square
#print axioms Sharpness.integrand_bound
#print axioms Sharpness.derivative_bound
