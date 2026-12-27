import Sharpness.LargeProof
import Sharpness.MirrorBound

/-! Rescaling the boundary estimate and applying the anti-eigenfunction equation at its fixed point. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace Sharpness.Mellin.Mirror
open MeasureTheory Set
open scoped Real
variable {k : ℕ} {f : ℝ → ℂ} {R N : ℝ}

private theorem norm_left (hR : 0 < R) (hN : 0 < N) (z : ℂ) (hz : z.re = 0) :
    ‖scaledMellin k R N f z‖ = (R^2)^k * ‖mellin f (2*k*z)‖ / N := by
  have ht : (2*(k:ℂ)*(1-z)).re = ((2*k:ℕ):ℝ) := by simp [Complex.mul_re,hz]
  rw [scaledMellin,norm_div,norm_mul,Complex.norm_of_nonneg hN.le,
    Complex.norm_cpow_eq_rpow_re_of_pos hR,ht,Real.rpow_natCast,pow_mul]

theorem rescale (hk : 0 < k) (hR : 0 < R) (hN : 0 < N)
    {S : ℝ} (hS : 0 < S) (hs : S^2 = 9*(2*k:ℝ)/100)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖scaledMellin k S N f z‖ * ‖stripPoly k z‖ ≤ stripBase^k)
    (z : ℂ) (hz : z.re = 0) :
    ‖scaledMellin k R N f z‖ * ‖stripPoly k z‖ ≤ (π*R^2/k)^k := by
  have h := h0 z hz
  rw [norm_left hS hN z hz] at h
  rw [norm_left hR hN z hz]
  have he : π*R^2/k * S^2 = stripBase*R^2 := by
    rw [hs,stripBase];field_simp;ring
  apply (mul_le_mul_iff_left₀ (show 0 < (S^2)^k by positivity)).mp
  rw [← mul_pow,he,mul_pow]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h (by positivity))

theorem center_zero (hk : 0 < k)
    (he : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      Complex.Gamma (k*(1-z)) * mellin f (2*k*z) =
        -(π:ℂ)^(k-2*k*z) * Complex.Gamma (k*z) * mellin f (2*k*(1-z))) :
    scaledMellin k R N f (1/2) = 0 := by
  have h := he (1/2) (by norm_num) (by norm_num)
  rw [show (1:ℂ)-1/2 = 1/2 by norm_num,
      show (k:ℂ)-2*k*(1/2) = 0 by ring,Complex.cpow_zero,neg_one_mul,neg_mul] at h
  have hg : Complex.Gamma ((k:ℂ)*(1/2)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [Complex.mul_re];positivity)
  have eq := (CharZero.eq_neg_self_iff).mp h
  have hu := (mul_eq_zero.mp eq).resolve_left hg
  rw [scaledMellin,hu,mul_zero,zero_div]

#print axioms rescale
#print axioms center_zero
end Sharpness.Mellin.Mirror
