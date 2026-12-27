import Sharpness.Packing

/-!
# Changing the separation in the Cohn–Elkies linear program

Dilation applies to each real radial Schwartz competitor. The two
infimum inequalities use opposite dilations and require no optimizer.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped FourierTransform SchwartzMap
namespace Sharpness.Packing
open HalfMass

theorem ratio_scale (d : ℕ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    {x : ℝ} (hx : x ∈ Ratios (Space d) r) :
    (r/s)^d * x ∈ Ratios (Space d) s := by
  obtain ⟨f,h,rfl⟩ := hx
  let a := r/s
  have ha : 0 < a := div_pos hr hs
  let F : 𝓢(Space d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scale ha) f
  have hF (x : Space d) : F x = f (a • x) := rfl
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hH (x : Space d) : 𝓕 F x = (a ^ d)⁻¹ • 𝓕 f (a⁻¹ • x) := by
    have hR := rescale f ha x
    rw [hdim] at hR
    exact hR
  refine ⟨F, ⟨?_, fun x => h.real _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y hxy
    rw [hF, hF]
    apply h.radial
    change ‖x‖ = ‖y‖ at hxy
    change ‖a • x‖ = ‖a • y‖
    rw [norm_smul, norm_smul, hxy]
  · intro x
    rw [hH, Complex.smul_im, h.realHat, smul_zero]
  · rw [hH, smul_zero, Complex.smul_re, smul_eq_mul]
    exact mul_pos (inv_pos.mpr (pow_pos ha _)) h.pos
  · intro x
    rw [hH, Complex.smul_re, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _)) (h.nonneg _)
  · intro x hx
    rw [hF]
    apply h.tail
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact (div_mul_cancel₀ r hs.ne').symm.trans_le (mul_le_mul_of_nonneg_left hx ha.le)
  · rw [hF, hH, smul_zero, smul_zero, Complex.smul_re, smul_eq_mul]
    change (a ^ d) * _ = _
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
    ring

theorem lp_scale_le (d : ℕ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    LP d s ≤ (r/s)^d * LP d r := by
  rw [mul_comm, ← div_le_iff₀ (pow_pos (div_pos hr hs) d)]
  apply le_csInf (Ratios_nonempty _ hr)
  intro x hx
  rw [div_le_iff₀ (pow_pos (div_pos hr hs) d), mul_comm]
  exact csInf_le (ratios_bdd (Space d) s) (ratio_scale d r s hr hs hx)

theorem lp_scale (d : ℕ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    LP d s = (r/s)^d * LP d r := by
  apply le_antisymm (lp_scale_le d r s hr hs)
  have h := mul_le_mul_of_nonneg_left (lp_scale_le d s r hs hr)
    (pow_pos (div_pos hr hs) d).le
  rwa [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hs.ne', div_self hr.ne',
    one_pow, one_mul] at h

#print axioms ratio_scale
#print axioms lp_scale_le
#print axioms lp_scale

end Sharpness.Packing
