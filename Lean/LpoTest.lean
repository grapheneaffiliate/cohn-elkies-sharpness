import Sharpness.CESmoothing
import Sharpness.CEOptimal
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The full class of continuous integrable test functions with the Cohn–Elkies signs. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

/-- The exterior signs and normalization for a continuous integrable function.
No rotation invariance, transform integrability or quantitative decay is required. -/
structure Test (r : ℝ) (f : Space d → ℂ) : Prop where
  cont : Continuous f
  int : Integrable f
  real : ∀ x, (f x).im = 0
  spectrum : ∀ w, (𝓕 f w).im = 0
  pos : 0 < (𝓕 f 0).re
  nonneg : ∀ w, 0 ≤ (𝓕 f w).re
  tail : ∀ x, r ≤ ‖x‖ → (f x).re ≤ 0

def Outside (R : ℝ) (f : Space d → ℂ) : Prop := ∀ x, R ≤ ‖x‖ → f x = 0

theorem Outside.compact (h : Outside R f) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) R)
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt (fun hh => hx (h x hh.le))

theorem Test.contHat (h : Test r f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ h.int

theorem Cutoff_outside {u : 𝓢(Space d,ℂ)} (hu : Feasible u R) (hp : ∀ x, 0 ≤ (u x).re) :
    Outside R (u : Space d → ℂ) := by
  intro x hx
  exact Complex.ext (le_antisymm (hu.tail x hx) (hp x)) (hu.real x)

theorem test_of_schwartz {u : 𝓢(Space d,ℂ)} (hu : Feasible u r) :
    Test r (u : Space d → ℂ) :=
  ⟨u.continuous,u.integrable,hu.real,hu.realHat,hu.pos,hu.nonneg,hu.tail⟩

theorem zero_transform (f : Space d → ℂ) : 𝓕 f 0 = ∫ x, f x := by
  simp [Real.fourier_eq']

theorem origin_ratio {u : 𝓢(Space d,ℂ)} (hu : Feasible u r) :
    LP d r * (𝓕 u 0).re ≤ (u 0).re :=
  (le_div_iff₀ hu.pos).mp (csInf_le (ratios_bdd _ _) ⟨u,hu,rfl⟩)

#print axioms Test.contHat
#print axioms Outside.compact
#print axioms Cutoff_outside
#print axioms test_of_schwartz
#print axioms zero_transform
#print axioms origin_ratio

end Sharpness.Packing.Extension
