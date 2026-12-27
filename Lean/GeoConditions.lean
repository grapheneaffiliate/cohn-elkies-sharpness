import GeoSpan

/-! A simultaneous system of geometric consequences of sharpness. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

structure RegularGeometry (r : ℝ) (f : Space d → ℂ) (δ : ℝ) : Prop
    extends ContactGeometry r f δ where
  normalized : LP d r = 1
  paths : LocalPaths r f
  span : LocalSpan r f

theorem equality_regular (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    5 ≤ d ∧ ∃ (S : Set (Space d)) (f : Space d → ℂ) (δ : ℝ),
      EqualityData (unitRadius d) S f ∧ QuietWindows (unitRadius d) S f ∧
      RegularGeometry (unitRadius d) f δ := by
  obtain ⟨h5,S,f,δ,hS,hq,hg,hp⟩ := equality_local_paths hd hr he
  have hu := lp_unit d (by omega)
  exact ⟨h5,S,f,δ,hS,hq,hg,hu,hp,local_span (by omega) (unitRadius_pos d) hu hg⟩

#print axioms equality_regular
end Sharpness.Packing
