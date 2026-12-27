import Sharpness.LargeStrip
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Inversion on the center line

Let N denote the full radial L¹ integral without the area of the unit
sphere. The rational decay from the strip dominates the inverse Mellin
integral, which gives an inner mass bound of 5N/16.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Sharpness.Mellin
open MeasureTheory Set Complex.HadamardThreeLines
open scoped Real

variable {k : ℕ} {f : ℝ → ℂ} {R N : ℝ}

def scaledMellin (k : ℕ) (R N : ℝ) (f : ℝ → ℂ) (z : ℂ) :=
  (R:ℂ)^(2*(k:ℂ)*(1-z)) * mellin f (2*k*z) / (N:ℂ)

private theorem center_bound (hk : 0 < k) (hR : 0 < R) (hN : 0 < N)
    (h : ∀ z : ℂ, z.re = 1/2 → ‖scaledMellin k R N f z‖ ≤ (1/16:ℝ)/(1+z.im^2/18))
    (y : ℝ) :
    ‖mellin f (↑(k:ℝ) + y * Complex.I)‖ ≤
      (N / R^k / 16) * (1 + ((1/(10*k))*y)^2)⁻¹ := by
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
  have hcmp : 1 + (1/(10*(k:ℝ))*y)^2 ≤ 1 + (y/(2*k))^2/18 := by
    field_simp
    nlinarith [sq_nonneg y]
  have hh' := hh.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hcmp)
  rw [div_le_iff₀ hN] at hh'
  apply (mul_le_mul_iff_right₀ (pow_pos hR k)).mp
  refine hh'.trans_eq ?_
  field_simp

private theorem estimate_profile (hk : 0 < k) (hR : 0 < R) (hN : 0 < N)
    (hf : Continuous f) (hc : MellinConvergent f ↑(k:ℝ))
    (hm : Continuous (fun y : ℝ => mellin f (↑(k:ℝ) + y * Complex.I)))
    (h : ∀ z : ℂ, z.re = 1/2 → ‖scaledMellin k R N f z‖ ≤ (1/16:ℝ)/(1+z.im^2/18))
    (x : ℝ) (hx : 0 < x) :
    x^(2*k-1) * ‖f x‖ ≤ x^(k-1) * (5*k*N/(16*R^k)) := by
  have hkr : 0 < (k:ℝ) := by positivity
  have hb : 0 < 1/(10*(k:ℝ)) := by positivity
  have hi := (integrable_inv_one_add_mul_sq hb.ne').const_mul (N / R^k / 16)
  have hv : Complex.VerticalIntegrable (mellin f) (k:ℝ) :=
    hi.mono' hm.aestronglyMeasurable (.of_forall (center_bound hk hR hN h))
  have hu : (∫ y : ℝ, ‖mellin f (↑(k:ℝ) + y * Complex.I)‖) ≤
      (N / R^k / 16) * (π / (1/(10*k))) := by
    rw [← abs_of_pos hb, ← integral_univ_inv_one_add_mul_sq, ← integral_const_mul]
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

theorem mass_of_strip (hk : 500 ≤ k) (hR : 0 < R) (hN : 0 < N)
    (hf : Continuous f) (hc : MellinConvergent f ↑(k:ℝ))
    (hm : Continuous (fun y : ℝ => mellin f (↑(k:ℝ) + y * Complex.I)))
    (hd : DifferentiableOn ℂ (scaledMellin k R N f) (verticalClosedStrip 0 1))
    (hb : BddAbove ((norm ∘ scaledMellin k R N f) '' verticalClosedStrip 0 1))
    (h0 : ∀ z : ℂ, z.re = 0 → ‖scaledMellin k R N f z‖ * ‖stripPoly k z‖ ≤ stripBase^k)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖scaledMellin k R N f z‖ ≤ 1) :
    (∫ r in Ioo (0:ℝ) R, r^(2*k-1) * ‖f r‖) < N/2 := by
  have hk' : 0 < k := by omega
  have hkr : 0 < (k:ℝ) := by positivity
  have hp : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g (Ioo 0 R) := by
    intro g hg
    exact (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have he := estimate_profile hk' hR hN hf hc hm (large_strip hk _ hd hb h0 h1)
  calc
    _ ≤ ∫ x in Ioo (0:ℝ) R, x^(k-1) * (5*k*N/(16*R^k)) :=
      setIntegral_mono_on (hp _ (by fun_prop)) (hp _ (by fun_prop)) measurableSet_Ioo
        (fun x hx => he x hx.1)
    _ = 5*N/16 := by
      rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hR.le,integral_pow,Nat.sub_add_cancel hk',
        zero_pow hk'.ne',sub_zero,← Nat.cast_one (R := ℝ), ← Nat.cast_add,
        Nat.sub_add_cancel hk']
      field_simp
    _ < _ := by linarith

#print axioms mass_of_strip

end Sharpness.Mellin
