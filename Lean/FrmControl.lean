import FrmEight
import Sharpness.CEExamples

/-! The evenness assumption is necessary. The ordinary cubic lattice has covolume one but carries a unit vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


theorem cubic :
    ZLattice.covolume Example.L volume = 1 ∧ IntegralHull Example.L ∧
    ¬∃ e : Orientation, e '' (Example.L : Set (Space 8)) = (Eight.lattice : Set (Space 8)) := by
  refine ⟨Example.witcov, Example.witint, ?_⟩
  rintro ⟨e,h⟩
  have hv : Example.e 0 ∈ Example.L := Submodule.subset_span ⟨0,rfl⟩
  have hu : ‖e (Example.e 0)‖ = 1 := by rw [e.norm_map,Example.e.norm_eq_one]
  apply EvenGrid.not_unit Eight.even_norm hu
  change _ ∈ (Eight.lattice : Set (Space 8))
  rw [← h]
  exact ⟨_,hv,rfl⟩


#print axioms cubic
end Sharpness.Packing.Frame
