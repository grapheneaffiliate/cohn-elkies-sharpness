import FrmOrient
import Sharpness.ExEight

/-! Identification with the triangular basis of the explicit eight-dimensional positive example. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


theorem contains_Eight {e : Orientation} (hf : PartialFrame L e 8) (hh : e.symm half ∈ L) :
    ∀ y ∈ Eight.lattice, e.symm y ∈ L := by
  let g := e.symm.toLinearEquiv.toLinearMap.restrictScalars ℤ
  suffices h : Eight.lattice ≤ L.comap g from fun _ hy => h hy
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change e.symm (Eight.basis i) ∈ L
  rw [Eight.basis_eq,Eight.generators]
  split
  · exact hh
  split
  · rw [map_add]
    change axis e 7 + axis e 7 ∈ L
    have h := hf.mem 7 (by decide)
    convert L.sub_mem (L.add_mem h h) hf.double using 1
    abel
  · rw [map_sub]
    change axis e i - axis e 7 ∈ L
    convert L.sub_mem (hf.mem i i.isLt) (hf.mem 7 (by decide)) using 1
    abel

/-- Every even unimodular lattice of rank eight is a rotation or reflection of E₈. -/
theorem unique [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L volume = 1) (he : EvenGrid L) (hi : IntegralHull L) :
    ∃ e : Orientation, e '' (L : Set (Space 8)) = (Eight.lattice : Set (Space 8)) := by
  obtain ⟨e,hf,hh⟩ := oriented hc he hi
  have h := contains_Eight hf hh
  refine ⟨e,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply (self_dual_of_integral Eight.lattice Eight.integral Eight.volume_one _).mpr
    intro y hy
    rw [← e.symm.inner_map_map,e.symm_apply_apply]
    exact hi _ hx _ (h y hy)
  · exact fun y hy => ⟨_,h y hy,e.apply_symm_apply y⟩

theorem example_eight :
    ∃ e : Orientation, e '' (Eight.lattice : Set (Space 8)) = (Eight.lattice : Set (Space 8)) :=
  unique Eight.volume_one Eight.even_norm Eight.integral


#print axioms contains_Eight
#print axioms unique
#print axioms example_eight
end Sharpness.Packing.Frame
