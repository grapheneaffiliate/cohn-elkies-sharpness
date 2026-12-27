import Sharpness.MirrorIntegral
import Sharpness.MirrorBound

/-! Mellin inversion against the integrable majorant with exact rational numerator. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Mellin.Mirror
open MeasureTheory Set
open scoped Real
variable {k : ℕ} {f : ℝ → ℂ} {R N A : ℝ}

private theorem center_bound (hk : 0 < k) (hR : 0 < R) (hN : 0 < N)
    (h : ∀ z : ℂ, z.re = 1/2 → ‖scaledMellin k R N f z‖ ≤ (157/25:ℝ)*A*|z.im|/(1+A*z.im^2)^5)
    (y : ℝ) :
    ‖mellin f (↑(k:ℝ) + y * Complex.I)‖ ≤
      (N / R^k * (157/25)) * wave A (y/(2*k)) := by
  have hkr : 0 < (k:ℝ) := by positivity
  let z : ℂ := 1/2 + ((y/(2*k):ℝ) : ℂ) * Complex.I
  have hr : z.re = 1/2 :=
    (show ∀ t : ℝ, ((1/2:ℂ) + t * Complex.I).re = 1/2 by intro t; simp) _
  have hi : z.im = y/(2*k) :=
    (show ∀ t : ℝ, ((1/2:ℂ) + t * Complex.I).im = t by intro t; simp) _
  have he : 2*k*z = ↑(k:ℝ) + y * Complex.I := by
    unfold z
    push_cast
    field_simp
  have hw : (2*(k:ℂ)*(1-z)).re = (k:ℝ) := by
    simp [Complex.mul_re,hr]
    ring
  have hh := h z hr
  rw [scaledMellin,norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hR,hw,
    Real.rpow_natCast,he,Complex.norm_of_nonneg hN.le,hi] at hh
  rw [div_le_iff₀ hN] at hh
  apply (mul_le_mul_iff_right₀ (pow_pos hR k)).mp
  refine hh.trans_eq ?_
  unfold wave
  field_simp

private theorem estimate_profile (hA : 0 < A) (hk : 0 < k) (hR : 0 < R) (hN : 0 < N)
    (hf : Continuous f) (hc : MellinConvergent f ↑(k:ℝ))
    (hm : Continuous (fun y : ℝ => mellin f (↑(k:ℝ) + y * Complex.I)))
    (h : ∀ z : ℂ, z.re = 1/2 → ‖scaledMellin k R N f z‖ ≤ (157/25:ℝ)*A*|z.im|/(1+A*z.im^2)^5)
    (x : ℝ) (hx : 0 < x) :
    x^(2*k-1) * ‖f x‖ ≤ x^(k-1) * (157*k*N/(100*π*R^k)) := by
  have hkr : 0 < (k:ℝ) := by positivity
  obtain ⟨hw,hv'⟩ := wave_stretch hA hk
  have hi := hw.const_mul (N / R^k * (157/25))
  have hv : Complex.VerticalIntegrable (mellin f) (k:ℝ) :=
    hi.mono' hm.aestronglyMeasurable (.of_forall (center_bound hk hR hN h))
  have hu : (∫ y : ℝ, ‖mellin f (↑(k:ℝ) + y * Complex.I)‖) ≤
      (N / R^k * (157/25)) * (k/2) := by
    rw [← hv', ← integral_const_mul]
    exact integral_mono (Integrable.norm hv) hi (center_bound hk hR hN h)
  rw [← mellinInv_mellin_eq _ _ hx hc hv (hf.continuousAt), mellinInv,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have he (y : ℝ) : ‖(x:ℂ) ^ (-(↑(k:ℝ) + y * Complex.I))‖ = (x^k)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp [Real.rpow_neg hx.le]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm _) (by positivity)) (by positivity)) ?_
  simp only [norm_smul,he,integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)) (by positivity)) ?_
  rw [show 2*k-1 = (k-1)+k by omega,pow_add]
  apply le_of_eq
  field_simp
  ring

theorem mass_of_bound (hA : 0 < A) (hk : 0 < k) (hR : 0 < R) (hN : 0 < N)
    (hf : Continuous f) (hc : MellinConvergent f ↑(k:ℝ))
    (hm : Continuous (fun y : ℝ => mellin f (↑(k:ℝ) + y * Complex.I)))
    (h : ∀ z : ℂ, z.re = 1/2 → ‖scaledMellin k R N f z‖ ≤
      (157/25:ℝ)*A*|z.im|/(1+A*z.im^2)^5) :
    (∫ r in Ioo (0:ℝ) R, r^(2*k-1) * ‖f r‖) < N/2 := by
  have hkr : 0 < (k:ℝ) := by positivity
  have hp : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g (Ioo 0 R) := by
    intro g hg
    exact (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have he := estimate_profile hA hk hR hN hf hc hm h
  calc
    _ ≤ ∫ x in Ioo (0:ℝ) R, x^(k-1) * (157*k*N/(100*π*R^k)) :=
      setIntegral_mono_on (hp _ (by fun_prop)) (hp _ (by fun_prop)) measurableSet_Ioo
        (fun x hx => he x hx.1)
    _ = 157*N/(100*π) := by
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hR.le,integral_pow,Nat.sub_add_cancel hk,
        zero_pow hk.ne',sub_zero,← Nat.cast_one (R := ℝ), ← Nat.cast_add,
        Nat.sub_add_cancel hk]
      field_simp
    _ < _ := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [hN,mul_lt_mul_of_pos_left Real.pi_gt_d4 hN]

#print axioms mass_of_bound

end Sharpness.Mellin.Mirror
