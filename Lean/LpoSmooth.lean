import LpoTest

/-! Convolution with the nonnegative autocorrelation gives a compact Schwartz function. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

theorem smooth_compact (hf : Test r f) (ho : Outside R f)
    (u : 𝓢(Space d,ℂ)) (hu : Feasible u t) (hp : ∀ x, 0 ≤ (u x).re) :
    ∃ g : 𝓢(Space d,ℂ), (∀ x, g x = ∫ y, u y * f (x-y)) ∧
      (∀ x, 𝓕 g x = 𝓕 u x * 𝓕 f x) ∧
      (∀ x, (g x).re = ∫ y, (u y).re * (f (x-y)).re) ∧ (∀ x, (g x).im = 0) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  have hcu := (Cutoff_outside hu hp).compact
  have h : HasCompactSupport (convolution (u : Space d → ℂ) f L volume) :=
    hcu.convolution L ho.compact
  have hs : ContDiff ℝ ∞ (convolution (u : Space d → ℂ) f L volume) :=
    hcu.contDiff_convolution_left (n:=⊤) L (u.smooth ⊤) hf.int.locallyIntegrable
  let g := h.toSchwartzMap hs
  have hg (x : Space d) : g x = ∫ y, u y * f (x-y) := rfl
  have hF (x : Space d) : 𝓕 g x = 𝓕 u x * 𝓕 f x :=
    Real.fourier_mul_convolution_eq (u.integrable (μ:=volume)) hf.int x
  have hi (x : Space d) : Integrable (fun y => u y * f (x-y)) :=
    hcu.convolutionExists_left L u.continuous hf.int.locallyIntegrable x
  refine ⟨g,hg,hF,?_,?_⟩
  · intro x
    have hr : (∫ y, (u y * f (x-y)).re) = (∫ y, u y * f (x-y)).re := integral_re (hi x)
    rw [hg, ← hr]
    apply integral_congr_ae
    filter_upwards with y
    rw [Complex.mul_re,hu.real,zero_mul,sub_zero]
  intro x
  have him : (∫ y, (u y * f (x-y)).im) = (∫ y, u y * f (x-y)).im := integral_im (hi x)
  rw [hg,← him]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  change (u y * f (x-y)).im = 0
  rw [Complex.mul_im,hu.real,hf.real,mul_zero,zero_mul,add_zero]

#print axioms smooth_compact

end Sharpness.Packing.Extension
