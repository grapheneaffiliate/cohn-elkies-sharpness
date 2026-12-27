import VolClassification
import RgdControl
import SpherePacking.Basic.SpherePacking

/-! Comparison with the standard SpherePackingConstant, whose supremum includes all positive separations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Volume
open HalfMass Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem packing_sep (P : SpherePacking d) : Separated P.separation P.centers :=
  fun {x} hx {y} hy hne => P.centers_dist' x y hx hy hne

theorem packing_period (P : PeriodicSpherePacking d) : PeriodLattice P.centers := by
  refine ⟨P.lattice,inferInstance,inferInstance,fun z hz x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · rw [add_comm]
    exact P.lattice_action hz h
  have ha := P.lattice_action (P.lattice.neg_mem hz) h
  rwa [show -z+(x+z) = x by abel] at ha

theorem packing_balls (P : SpherePacking d) : P.balls = covered P.separation P.centers := by
  ext x
  simp [SpherePacking.balls,covered]

theorem packing_fraction (P : SpherePacking d) :
    P.density = fraction P.separation P.centers := by
  unfold SpherePacking.density fraction value
  apply limsup_congr
  filter_upwards with R
  unfold SpherePacking.finiteDensity ratio occupied
  rw [packing_balls]

def asPacking (S : Set (Space d)) (hr : 0 < r) (hs : Separated r S) : SpherePacking d where
  centers := S
  separation := r
  separation_pos := hr
  centers_dist := fun x y h => hs x.property y.property fun e => h (Subtype.ext e)

theorem constant_eq (d : ℕ) (r : ℝ) (hr : 0 < r) : SpherePackingConstant d = optimum d r := by
  unfold SpherePackingConstant
  apply le_antisymm
  · refine iSup_le fun P => ?_
    rw [packing_fraction,scale d hr P.separation_pos]
    exact le_iSup₂_of_le P.centers (packing_sep P) le_rfl
  refine iSup₂_le fun S hs => ?_
  apply le_iSup_of_le (asPacking S hr hs)
  rw [packing_fraction]
  exact le_rfl

theorem native_classification (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    SpherePackingConstant d ≤ bound d r ∧
    (SpherePackingConstant d = bound d r ↔ d = 8 ∨ d = 24) := by
  rw [constant_eq d r hr]
  exact classification d hd r hr

theorem native_eight : SpherePackingConstant 8 = ENNReal.ofReal (π^4 / 384) :=
  (constant_eq 8 1 one_pos).trans (eight 1 one_pos)

theorem native_twenty_four :
    SpherePackingConstant 24 = ENNReal.ofReal (π^12 / ↑(Nat.factorial 12)) :=
  (constant_eq 24 1 one_pos).trans (twenty_four 1 one_pos)


#print axioms packing_sep
#print axioms packing_period
#print axioms packing_balls
#print axioms packing_fraction
#print axioms constant_eq
#print axioms native_classification
#print axioms native_eight
#print axioms native_twenty_four
end Sharpness.Packing.Volume
