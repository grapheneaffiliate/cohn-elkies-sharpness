import Sharpness.HalfMass
import Mathlib.Analysis.Fourier.Convolution

/-!
# Nonemptiness of the radial Schwartz linear program

Apply a one-dimensional smooth bump to the squared norm and convolve
the resulting even function with itself. Every positive separation is
allowed. The supports lie in open balls, including the boundary case.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Function MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace SchwartzMap ComplexConjugate

namespace Sharpness.HalfMass

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem transform_real {f : V → ℂ} (hr : IsRadial f) (h : ∀ x, (f x).im = 0)
    (w : V) : (𝓕 f w).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  calc
    conj (𝓕 f w) = 𝓕 f (-w) := by
      rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
      congr 1
      funext x
      simp only [smul_eq_mul, map_neg, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_eq_iff_im.mpr (h x), inner_neg_right, mul_neg, Complex.ofReal_neg, neg_mul]
    _ = _ := radial_even (radial_fourier hr) w

theorem bump_exists (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {s : ℝ} (hs : 0 < s) :
    ∃ f : 𝓢(V, ℂ), IsRadial (f : V → ℂ) ∧ (∀ x, (f x).im = 0) ∧
      (∀ x, 0 ≤ (f x).re) ∧ f 0 = 1 ∧ ∀ x, s ≤ ‖x‖ → f x = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨s^2 / 2, s^2, by positivity, by nlinarith⟩
  let u : V → ℂ := fun x => b (‖x‖^2)
  have hz (x : V) (hx : s ≤ ‖x‖) : u x = 0 := by
    have hdist : b.rOut ≤ dist (‖x‖^2) (0:ℝ) := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hs.le hx 2
    simp only [u, b.zero_of_le_dist hdist, Complex.ofReal_zero]
  have hcompact : HasCompactSupport u := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:V) s)
    intro x hx
    exact hz _ (by simp [Metric.mem_closedBall] at hx; exact hx.le)
  have hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) u :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (contDiff_norm_sq ℝ))
  refine ⟨hcompact.toSchwartzMap hsmooth, ?_, fun _ => rfl, fun _ => b.nonneg, ?_, hz⟩
  · intro x y hxy
    change ‖x‖ = ‖y‖ at hxy
    change u x = u y
    simp only [u, hxy]
  · change u 0 = 1
    have heq := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [u, heq]

theorem feasible_exists (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {r : ℝ} (hr : 0 < r) :
    ∃ f : 𝓢(V, ℂ), Feasible f r := by
  obtain ⟨u, hu, hui, hup, hu0, huz⟩ := bump_exists V (half_pos hr)
  let f := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) u u
  have hf (x : V) : f x = ∫ y, u y * u (x-y) := by
    simp only [f, SchwartzMap.convolution_apply, convolution_def, ContinuousLinearMap.mul_apply']
  have hF (x : V) : 𝓕 f x = 𝓕 u x * 𝓕 u x := by
    simp only [f, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply']
  have hui' (x : V) : (𝓕 u x).im = 0 := transform_real hu hui x
  have hup' : 0 < (𝓕 u 0).re := by
    have hi := u.integrable (μ := (volume : Measure V))
    have hpos : 0 < ∫ x, (u x).re := integral_pos_of_integrable_nonneg_ne_zero
      (x := 0) (Complex.continuous_re.comp u.continuous) hi.re hup
      (by simp [hu0])
    have hre : (∫ x, (u x).re) = (∫ x, u x).re := integral_re hi
    rwa [hre, integral_at_zero] at hpos
  have hfr : IsRadial (𝓕 (f : V → ℂ)) := by
    intro x y hxy
    change 𝓕 f x = 𝓕 f y
    have hu' : 𝓕 u x = 𝓕 u y := radial_fourier hu hxy
    rw [hF, hF, hu']
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have heq := f.continuous.fourierInv_fourier_eq f.integrable ((𝓕 f).integrable (μ := volume))
    rw [← heq, Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
    apply radial_fourier hfr
    change ‖-x‖ = ‖-y‖
    rw [norm_neg, norm_neg]
    exact hxy
  · intro x
    rw [hf, ← Complex.conj_eq_iff_im, ← integral_conj]
    congr 1
    funext y
    rw [map_mul, Complex.conj_eq_iff_im.mpr (hui y), Complex.conj_eq_iff_im.mpr (hui (x-y))]
  · intro x
    rw [hF, Complex.mul_im, hui']
    ring
  · rw [hF, Complex.mul_re, hui', zero_mul, sub_zero]
    exact mul_pos hup' hup'
  · intro x
    rw [hF, Complex.mul_re, hui', zero_mul, sub_zero]
    exact mul_self_nonneg _
  · intro x hx
    have heq (y : V) : u y * u (x-y) = 0 := by
      rcases le_or_gt (r/2) ‖y‖ with hy | hy
      · rw [huz y hy, zero_mul]
      · have hxy : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
          simpa using norm_add_le (x-y) y
        rw [huz (x-y) (by linarith), mul_zero]
    simp [hf, heq]

theorem Ratios_nonempty (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {r : ℝ} (hr : 0 < r) :
    (Ratios V r).Nonempty := by
  obtain ⟨f, hf⟩ := feasible_exists V hr
  exact ⟨_, f, hf, rfl⟩

#print axioms transform_real
#print axioms bump_exists
#print axioms feasible_exists
#print axioms Ratios_nonempty
end Sharpness.HalfMass
