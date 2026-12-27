import Sharpness.Packing

/-!
# Nonnegative energy of a finite set against a background measure

For any two finite measures, the physical double integral agrees with
the real part of the product of their Fourier amplitudes weighted by
the Fourier transform of f. For the quadratic expression the spectral
integrand is a nonnegative multiplier times a sum of two squares.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace SchwartzMap ComplexConjugate
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ}

/-- The Fourier phase at frequency w, using Mathlib's negative sign convention. -/
def phase (w x : Space d) : ℂ :=
  Complex.exp ((-2*π*⟪w,x⟫ : ℝ) * Complex.I)

private theorem phase_norm (w x : Space d) : ‖phase w x‖ = 1 := by
  simp [phase, Complex.norm_exp]

private theorem phase_diff (w x y : Space d) :
    phase w (x-y) = phase w x * conj (phase w y) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    inner_sub_right, mul_sub, Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

private def amplitude (μ : Measure (Space d)) (w : Space d) : ℂ :=
  ∫ x, phase w x ∂μ

private def kernel (f : 𝓢(Space d, ℂ)) (p : Space d × Space d) (w : Space d) : ℂ :=
  phase w (p.1 - p.2) * 𝓕 f w

private theorem kernel_norm (f : 𝓢(Space d, ℂ)) (p : Space d × Space d) (w : Space d) :
    ‖kernel f p w‖ = ‖𝓕 f w‖ := by
  rw [kernel, norm_mul, phase_norm, one_mul]

private theorem inv_phase (g : 𝓢(Space d, ℂ)) (x : Space d) :
    (∫ w, (phase w x * g w).re) = (𝓕 g x).re := by
  have hi : Integrable (fun w => phase w x * g w) := by
    refine g.integrable.norm.mono' ?_ (.of_forall fun w => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold phase
      fun_prop
    · simp only [norm_mul, phase_norm, one_mul, le_refl]
  have e : (∫ w, phase w x * g w) = 𝓕 g x := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp only [smul_eq_mul, phase]
  exact (integral_re hi).trans (congrArg Complex.re e)

private theorem kernel_integral {f : 𝓢(Space d, ℂ)} {r : ℝ} (hf : HalfMass.Feasible f r)
    (p : Space d × Space d) :
    (∫ w, (kernel f p w).re) = (f (p.1-p.2)).re := by
  unfold kernel
  rw [inv_phase, HalfMass.fourier_square hf.radial]

private def weight (f : 𝓢(Space d, ℂ)) (μ ν : Measure (Space d)) (w : Space d) : ℝ :=
  (amplitude μ w * conj (amplitude ν w) * 𝓕 f w).re

private theorem kernel_product (f : 𝓢(Space d, ℂ)) (μ ν : Measure (Space d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (w : Space d) :
    (∫ p, (kernel f p w).re ∂μ.prod ν) = weight f μ ν w := by
  have hi : Integrable (fun p => kernel f p w) (μ.prod ν) := by
    refine (integrable_const ‖𝓕 f w‖).mono' ?_ (.of_forall fun p => (kernel_norm f p w).le)
    apply Continuous.aestronglyMeasurable
    unfold kernel phase
    fun_prop
  have h : (∫ p, kernel f p w ∂μ.prod ν) = amplitude μ w * conj (amplitude ν w) * 𝓕 f w := by
    simp only [kernel, phase_diff, amplitude, integral_mul_const]
    rw [integral_prod_mul (phase w) (fun x => conj (phase w x)), integral_conj]
  exact (integral_re hi).trans (congrArg Complex.re h)

private theorem cross {f : 𝓢(Space d, ℂ)} {r : ℝ} (hf : HalfMass.Feasible f r)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (weight f μ ν) ∧
      (∫ x, ∫ y, (f (x-y)).re ∂ν ∂μ) = ∫ w, weight f μ ν w := by
  let K := fun p w => (kernel f p w).re
  have h : Integrable (Function.uncurry (kernel f)) ((μ.prod ν).prod volume) := by
    refine ((𝓕 f).integrable.norm.comp_snd (μ.prod ν)).mono' ?_
      (.of_forall fun p => (kernel_norm f p.1 p.2).le)
    apply Continuous.aestronglyMeasurable
    unfold Function.uncurry kernel phase
    fun_prop
  have hi : Integrable (Function.uncurry K) ((μ.prod ν).prod volume) := h.re
  have hl (p : Space d × Space d) : (∫ w, K p w) = (f (p.1-p.2)).re :=
    kernel_integral hf p
  have hr (w : Space d) : (∫ p, K p w ∂μ.prod ν) = weight f μ ν w :=
    kernel_product f μ ν w
  constructor
  · have u := hi.integral_prod_right
    change Integrable (fun w => ∫ p, K p w ∂μ.prod ν) at u
    simpa only [hr] using u
  · have u := hi.integral_prod_left
    change Integrable (fun p => ∫ w, K p w) (μ.prod ν) at u
    simp only [hl] at u
    rw [← integral_prod _ u]
    have q := integral_integral_swap hi
    simpa only [hl, hr] using q


private theorem spectral_weight {f : 𝓢(Space d, ℂ)} {r : ℝ} (hf : HalfMass.Feasible f r)
    (μ ν : Measure (Space d)) (a : ℝ) (w : Space d) :
    weight f μ μ w - 2*a*weight f μ ν w + a^2*weight f ν ν w =
      (𝓕 f w).re * ‖amplitude μ w - (a : ℂ)*amplitude ν w‖^2 := by
  simp only [weight, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.mul_im, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hf.realHat]
  ring

private theorem spectral_nonneg {f : 𝓢(Space d, ℂ)} {r : ℝ} (hf : HalfMass.Feasible f r)
    (μ ν : Measure (Space d)) (a : ℝ) (w : Space d) :
    0 ≤ weight f μ μ w - 2*a*weight f μ ν w + a^2*weight f ν ν w := by
  rw [spectral_weight hf]
  exact mul_nonneg (hf.nonneg w) (sq_nonneg _)

private theorem measure_identity {f : 𝓢(Space d, ℂ)} {r : ℝ} (hf : HalfMass.Feasible f r)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a : ℝ) :
    Integrable (fun w => weight f μ μ w - 2*a*weight f μ ν w + a^2*weight f ν ν w) ∧
    (∫ x, ∫ y, (f (x-y)).re ∂μ ∂μ) -
        2*a*(∫ x, ∫ y, (f (x-y)).re ∂ν ∂μ) +
        a^2*(∫ x, ∫ y, (f (x-y)).re ∂ν ∂ν) =
      ∫ w, weight f μ μ w - 2*a*weight f μ ν w + a^2*weight f ν ν w := by
  obtain ⟨hm, em⟩ := cross hf μ μ
  obtain ⟨hc, ec⟩ := cross hf μ ν
  obtain ⟨hn, en⟩ := cross hf ν ν
  have hs : Integrable (fun w => weight f μ μ w - 2*a*weight f μ ν w) :=
    hm.sub (hc.const_mul (2*a))
  refine ⟨hs.add (hn.const_mul (a^2)), ?_⟩
  rw [integral_add hs (hn.const_mul (a^2)),
    integral_sub hm (hc.const_mul (2*a)), integral_const_mul, integral_const_mul, em, ec, en]

private theorem measures {f : 𝓢(Space d, ℂ)} {r : ℝ} (hf : HalfMass.Feasible f r)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a : ℝ) :
    0 ≤ (∫ x, ∫ y, (f (x-y)).re ∂μ ∂μ) -
        2*a*(∫ x, ∫ y, (f (x-y)).re ∂ν ∂μ) +
        a^2*(∫ x, ∫ y, (f (x-y)).re ∂ν ∂ν) := by
  rw [(measure_identity hf μ ν a).2]
  exact integral_nonneg (spectral_nonneg hf μ ν a)


private theorem atomic (s : Finset (Space d)) (g : Space d → ℝ) :
    (∫ x, g x ∂∑ y ∈ s, Measure.dirac y) = ∑ x ∈ s, g x := by
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac]

theorem energy (d : ℕ) (r : ℝ) {f : 𝓢(Space d, ℂ)} (hf : HalfMass.Feasible f r)
    (s : Finset (Space d)) (B : Set (Space d)) (_hb : MeasurableSet B)
    (hfin : volume B ≠ ⊤) (a : ℝ) :
    0 ≤ (∑ x ∈ s, ∑ y ∈ s, (f (x-y)).re) -
        2*a*(∑ x ∈ s, ∫ y in B, (f (x-y)).re) +
        a^2 * (∫ x in B, ∫ y in B, (f (x-y)).re) := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hfin
  simpa only [atomic] using measures hf (∑ y ∈ s, Measure.dirac y) (volume.restrict B) a

private theorem amplitude_atomic (s : Finset (Space d)) (w : Space d) :
    amplitude (∑ y ∈ s, Measure.dirac y) w = ∑ y ∈ s, phase w y := by
  unfold amplitude
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac]

private theorem amplitude_bg (B : Set (Space d)) (w : Space d) :
    amplitude (volume.restrict B) w = ∫ x in B, phase w x := rfl

/-- Weighted squared Fourier discrepancy of a finite set from a background of density a. -/
def spectralIntegrand (f : 𝓢(Space d, ℂ)) (s : Finset (Space d)) (B : Set (Space d))
    (a : ℝ) (w : Space d) : ℝ :=
  (𝓕 f w).re * ‖(∑ x ∈ s, phase w x) - (a : ℂ) * (∫ x in B, phase w x)‖^2

theorem spectral_integrable (d : ℕ) (r : ℝ) {f : 𝓢(Space d, ℂ)} (hf : HalfMass.Feasible f r)
    (s : Finset (Space d)) (B : Set (Space d)) (_hb : MeasurableSet B)
    (hfin : volume B ≠ ⊤) (a : ℝ) :
    Integrable (spectralIntegrand f s B a) := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hfin
  change Integrable (fun w => spectralIntegrand f s B a w)
  simpa only [spectral_weight hf, amplitude_atomic, amplitude_bg, spectralIntegrand] using
    (measure_identity hf (∑ y ∈ s, Measure.dirac y) (volume.restrict B) a).1

theorem spectral_integrand_nonneg (d : ℕ) (r : ℝ) {f : 𝓢(Space d, ℂ)}
    (hf : HalfMass.Feasible f r) (s : Finset (Space d)) (B : Set (Space d))
    (a : ℝ) (w : Space d) : 0 ≤ spectralIntegrand f s B a w :=
  mul_nonneg (hf.nonneg w) (sq_nonneg _)

theorem spectral_energy (d : ℕ) (r : ℝ) {f : 𝓢(Space d, ℂ)} (hf : HalfMass.Feasible f r)
    (s : Finset (Space d)) (B : Set (Space d)) (_hb : MeasurableSet B)
    (hfin : volume B ≠ ⊤) (a : ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, (f (x-y)).re) -
        2*a*(∑ x ∈ s, ∫ y in B, (f (x-y)).re) +
        a^2 * (∫ x in B, ∫ y in B, (f (x-y)).re) =
    ∫ w, (𝓕 f w).re * ‖(∑ x ∈ s, phase w x) - (a:ℂ)*(∫ x in B, phase w x)‖^2 := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hfin
  simpa only [atomic, spectral_weight hf, amplitude_atomic, amplitude_bg] using
    (measure_identity hf (∑ y ∈ s, Measure.dirac y) (volume.restrict B) a).2

#print axioms spectral_integrand_nonneg
#print axioms spectral_integrable
#print axioms spectral_energy
#print axioms energy
end Sharpness.Packing
