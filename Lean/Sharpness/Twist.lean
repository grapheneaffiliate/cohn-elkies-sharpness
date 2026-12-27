import Sharpness.Gain

/-!
# Converting ray bounds to and from the logarithmic coordinate
-/

set_option autoImplicit false
open Real

namespace Sharpness

theorem twist_on_axis {F : ℂ → ℂ} {k D : ℝ}
    (hd : ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ D * Real.exp (-k * x)) (b : ℝ)
    (w : ℂ) (hw : w.im = 0) : ‖twist (tilt F k) b (Complex.exp w)‖ ≤ D := by
  have h : Complex.exp w = (Real.exp w.re : ℂ) := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, hw]
  rw [h, norm_twist, Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero, mul_one]
  exact tilt_norm_real.mpr (hd _ (Real.exp_pos _).le)

theorem untwist {T : ℂ → ℂ} {B b c : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hc : c = b ∨ c = -b) {z : ℂ} (hz : z ≠ 0)
    (ht : ‖twist T c (Complex.exp (Complex.log z))‖ ≤ B) :
    ‖T z‖ ≤ B * Real.exp (b * |z.im|) := by
  rw [Complex.exp_log hz, norm_twist, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)] at ht
  apply le_trans ht
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.exp_le_exp.mpr
  rcases hc with rfl | rfl
  · exact mul_le_mul_of_nonneg_left (le_abs_self _) hb
  · rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) hb

end Sharpness

#print axioms Sharpness.twist_on_axis
#print axioms Sharpness.untwist
