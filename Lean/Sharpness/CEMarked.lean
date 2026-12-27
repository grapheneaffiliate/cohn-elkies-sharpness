import Sharpness.CEOneBackground

/-! Positive semidefinite energy after adding an arbitrary real weight on
a marked finite set. The marked set may intersect the original set. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory Metric
open scoped FourierTransform Real RealInnerProductSpace SchwartzMap ComplexConjugate
noncomputable section
namespace Sharpness.Packing
open HalfMass

namespace Marked
variable {d : ℕ}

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


private theorem atomic (s : Finset (Space d)) (g : Space d → ℝ) :
    (∫ x, g x ∂∑ y ∈ s, Measure.dirac y) = ∑ x ∈ s, g x := by
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac]

private theorem amplitude_atomic (s : Finset (Space d)) (w : Space d) :
    amplitude (∑ y ∈ s, Measure.dirac y) w = ∑ y ∈ s, phase w y := by
  unfold amplitude
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac]

private theorem amplitude_bg (B : Set (Space d)) (w : Space d) :
    amplitude (volume.restrict B) w = ∫ x in B, phase w x := rfl

private theorem sq_identity (s t b F : ℂ) (a : ℝ) (h : F.im = 0) :
    F.re * ‖s-b‖^2 + 2*a*((t * conj s * F).re - (t * conj b * F).re) +
      a^2*(t * conj t * F).re = F.re * ‖s-b+(a:ℂ)*t‖^2 := by
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.mul_im,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,h]
  ring

private theorem square {r : ℝ} {f : 𝓢(Space d, ℂ)} (hf : Feasible f r)
    (s t : Finset (Space d)) (B : Set (Space d)) (a : ℝ) (w : Space d) :
    spectralIntegrand f s B 1 w +
      2*a*(weight f (∑ y ∈ t, Measure.dirac y) (∑ y ∈ s, Measure.dirac y) w -
        weight f (∑ y ∈ t, Measure.dirac y) (volume.restrict B) w) +
      a^2*weight f (∑ y ∈ t, Measure.dirac y) (∑ y ∈ t, Measure.dirac y) w =
    (𝓕 f w).re * ‖(∑ x ∈ s, phase w x) - (∫ x in B, phase w x) +
      (a : ℂ) * (∑ x ∈ t, phase w x)‖^2 := by
  simp only [spectralIntegrand,Complex.ofReal_one,one_mul,weight,amplitude_atomic,
    amplitude_bg]
  exact sq_identity _ _ _ _ _ (hf.realHat w)

end Marked

open Marked in
theorem marked_energy {d : ℕ} {r : ℝ} {f : 𝓢(Space d, ℂ)} (hf : Feasible f r)
    (s t : Finset (Space d)) (R a : ℝ) :
    0 ≤ (∫ w, spectralIntegrand f s (ball 0 R) 1 w) +
      2*a*((∑ x ∈ t, ∑ y ∈ s, (f (x-y)).re) -
        (∑ x ∈ t, ∫ y in ball (0 : Space d) R, (f (x-y)).re)) +
      a^2*(∑ x ∈ t, ∑ y ∈ t, (f (x-y)).re) := by
  let B := ball (0 : Space d) R
  let μ := ∑ y ∈ t, Measure.dirac y
  let ν := ∑ y ∈ s, Measure.dirac y
  let bg := volume.restrict B
  have : IsFiniteMeasure bg := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨hts,ets⟩ := cross hf μ ν
  obtain ⟨htb,etb⟩ := cross hf μ bg
  obtain ⟨htt,ett⟩ := cross hf μ μ
  simp only [μ,ν,bg,B,atomic] at ets etb ett
  have hs := spectral_integrable d r hf s B measurableSet_ball measure_ball_lt_top.ne 1
  have hi : Integrable (fun w => weight f μ ν w - weight f μ bg w) := hts.sub htb
  have hj : Integrable (fun w => spectralIntegrand f s B 1 w +
      2*a*(weight f μ ν w - weight f μ bg w)) := hs.add (hi.const_mul (2*a))
  rw [ets,etb,ett,← integral_sub hts htb,← integral_const_mul,← integral_const_mul,
    ← integral_add hs (hi.const_mul (2*a)),← integral_add hj (htt.const_mul (a^2))]
  apply integral_nonneg
  intro w
  exact (mul_nonneg (hf.nonneg w) (sq_nonneg _)).trans_eq (square hf s t B a w).symm

#print axioms marked_energy
end Sharpness.Packing
