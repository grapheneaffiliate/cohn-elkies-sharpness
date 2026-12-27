import Sharpness.Line
import Sharpness.Optimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Radial Fourier transforms as entire profiles

For a unit direction e, the squared-radius profile of the transform
is fourierLine f e evaluated at a square root. Complex descent makes
the choice of root immaterial. All estimates use Lebesgue measure in
an arbitrary finite-dimensional real inner product space.
-/

set_option autoImplicit false
open Function Filter Real MeasureTheory
open scoped RealInnerProductSpace FourierTransform

namespace Sharpness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem radial_fourier {f : V → ℂ} (hr : IsRadial f) : IsRadial (𝓕 f) := by
  rw [isRadial_iff_comp_linearIsometryEquiv]
  intro A
  funext w
  rw [comp_apply, ← Real.fourier_comp_linearIsometry, (isRadial_iff_comp_linearIsometryEquiv f).mp hr A]

theorem continuous_fourier {f : V → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

/-- The transform profile, in the squared-radius coordinate. -/
noncomputable def transformProfile (f : V → ℂ) (e : V) : ℂ → ℂ :=
  descend (fourierLine f e)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem radial_even {f : V → ℂ} (hf : IsRadial f) (x : V) : f (-x) = f x :=
  hf (norm_neg _)

theorem transformProfile_entire {f : V → ℂ} {e : V} {k : ℝ}
    (he : ‖e‖ = 1) (hf : Continuous f) (hr : IsRadial f)
    (hk : 0 < k) (hd : GaussianDecay f k) :
    Differentiable ℂ (transformProfile f e) :=
  descend_entire (line_entire he hf hk hd) (line_even (radial_even hr) e)

def IsProfile (f : V → ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ x : V, F ((‖x‖ ^ 2 : ℝ) : ℂ) = f x

theorem transformProfile_eval {f : V → ℂ} {e : V} (he : ‖e‖ = 1) (hf : IsRadial f) :
    IsProfile (𝓕 f) (transformProfile f e) := by
  intro v
  rw [transformProfile, Complex.ofReal_pow, descend_sq (line_even (radial_even hf) e), line_real]
  exact radial_fourier hf (by dsimp only; rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_norm])

theorem inversion_profile {f : V → ℂ} {e : V} (he : ‖e‖ = 1)
    (hc : Continuous f) (hr : IsRadial f) (h : Integrable f) (hg : Integrable (𝓕 f)) :
    IsProfile f (transformProfile (𝓕 f) e) := by
  have hi := hc.fourierInv_fourier_eq h hg
  intro v
  rw [transformProfile_eval he (radial_fourier hr) v]
  have hv := congrFun hi (-v)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, radial_even hr] at hv
  exact hv

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem IsProfile.decay_iff {f : V → ℂ} {F : ℂ → ℂ} (h : IsProfile f F)
    {e : V} (he : ‖e‖ = 1) (k : ℝ) : GaussianDecay f k ↔ Decays F k := by
  constructor
  · rintro ⟨D, hD, hd⟩
    refine ⟨D, hD, ?_⟩
    intro x hx
    have hi := hd (Real.sqrt x • e)
    rw [← h _, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx] at hi
    exact hi
  · rintro ⟨D, hD, hd⟩
    refine ⟨D, hD, ?_⟩
    intro x
    rw [← h x]
    exact hd _ (sq_nonneg _)

theorem transform_bound {f : V → ℂ} {e : V} {k l : ℝ}
    (he : ‖e‖ = 1) (h : GaussianDecay f k) (hl : 0 < l) (hlk : l < k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z : ℂ, ‖transformProfile f e z‖ ≤
      M * Real.exp (π ^ 2 / (2*l) * (‖z‖ - z.re)) := by
  obtain ⟨D, hd, hb⟩ := h
  let g := fun v : V => Real.exp (-(k-l) * ‖v‖ ^ 2)
  have hi : Integrable g := gaussian_integrable V (sub_pos.mpr hlk)
  let I := ∫ v : V, g v
  refine ⟨max 1 (D * I), le_max_left _ _, ?_⟩
  intro z
  let w := Complex.sqrt z
  let A := D * Real.exp (π ^ 2 * w.im ^ 2 / l)
  have hp : ‖transformProfile f e z‖ ≤ ∫ v, A * g v :=
    norm_integral_le_of_norm_le (hi.const_mul A)
      (Eventually.of_forall (integrand_bound he hd hb hl w))
  rw [integral_const_mul] at hp
  have hscale : π ^ 2 * w.im ^ 2 / l = π ^ 2 / (2*l) * (‖z‖ - z.re) := by
    rw [show w.im ^ 2 = _ from sqrt_im_sq z]
    field_simp
  refine hp.trans ?_
  change D * Real.exp (π ^ 2 * w.im ^ 2 / l) * I ≤ _
  rw [hscale, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem transform_growth {f : V → ℂ} {F : ℂ → ℂ} {e : V} (he : ‖e‖ = 1)
    (h : IsProfile f F) : FromPartner (transformProfile f e) F := by
  intro k hk hd m hm
  have hm0 := (show 0 < π ^ 2 / (2*k) by positivity).trans hm
  obtain ⟨l, hl, hlk⟩ := exists_between ((exchange hk hm0).mp hm)
  have hl0 := (show 0 < π ^ 2 / (2*m) by positivity).trans hl
  obtain ⟨M, hM, hb⟩ := transform_bound he ((h.decay_iff he k).mpr hd) hl0 hlk
  refine ⟨M, hM, ?_⟩
  intro z
  have hz : 0 ≤ ‖z‖ - z.re := sub_nonneg.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  apply (hb z).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hM)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((exchange hl0 hm0).mpr hl).le hz)

end Sharpness

#print axioms Sharpness.radial_fourier
#print axioms Sharpness.transformProfile_entire
#print axioms Sharpness.transformProfile_eval
#print axioms Sharpness.inversion_profile
#print axioms Sharpness.IsProfile.decay_iff
#print axioms Sharpness.transform_growth
