import VolRealize
import VolClassification

/-! All copies attain the sharp bound whenever the dimension is 8 or 24. Existence characterizes these dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Volume
open HalfMass Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem exact_ratio (h : d = 8 ∨ d = 24) (hr : 0 < r) : LP d r = (radius d/r)^d := by
  rw [radius_unit h,lp_eq_pow d (by omega) r hr]

theorem copies (hd : d = 8 ∨ d = 24) (hr : 0 < r) (hs : Shape r S) :
    Separated r S ∧ PeriodLattice S ∧ upper S = ENNReal.ofReal (LP d r) ∧
    Realized r (LP d r) S ∧ ∃ x ∈ S, ∃ y ∈ S, dist x y = r := by
  rw [exact_ratio hd hr]
  obtain ⟨hsep,hp,hu⟩ := copy_optimal hd hr hs
  exact ⟨hsep,hp,hu,copy_realized hd hr hs,(hs.minimum hr hd).2⟩

theorem realized_sharp (hd : 3 ≤ d) (hr : 0 < r)
    (hs : Realized r (LP d r) S) : d = 8 ∨ d = 24 := by
  obtain ⟨μ,A,hμ,ha,_⟩ := hs
  exact (eight_and_twenty_four d hd r hr).mp ((ha.stationary hr).sharp (by omega) hr)

theorem realized_iff (hd : 3 ≤ d) (hr : 0 < r) :
    (∃ S : Set (Space d), Realized r (LP d r) S) ↔ d = 8 ∨ d = 24 :=
  ⟨fun ⟨_,hs⟩ => realized_sharp hd hr hs,
    fun h => ⟨_,(copies h hr (scaled_model_shape d r)).2.2.2.1⟩⟩

theorem periodic_iff (hd : 3 ≤ d) (hr : 0 < r) :
    (∃ S : Set (Space d), Separated r S ∧ PeriodLattice S ∧ upper S = ENNReal.ofReal (LP d r)) ↔
      d = 8 ∨ d = 24 := by
  constructor
  · rintro ⟨S,hs,_,hu⟩
    exact (eight_and_twenty_four d hd r hr).mp (Repeats.sharp (by omega) hr hs hu)
  intro h
  obtain ⟨hs,hp,hu,_⟩ := copies h hr (scaled_model_shape d r)
  exact ⟨_,hs,hp,hu⟩

theorem nonrigid (h : d = 8 ∨ d = 24) (hr : 0 < r) :
    ∃ S : Set (Space d), Separated r S ∧ upper S = ENNReal.ofReal (LP d r) ∧ ¬ Shape r S := by
  rw [← MagicBridge.sharp h r hr]
  exact unrestricted_counterexample h hr


#print axioms exact_ratio
#print axioms copies
#print axioms realized_sharp
#print axioms realized_iff
#print axioms periodic_iff
#print axioms nonrigid
end Sharpness.Packing.Volume
