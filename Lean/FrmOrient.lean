import FrmHalf

/-! A reflection through one coordinate hyperplane exchanges the two possible half shifts. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


theorem orient {e : Orientation} (hf : PartialFrame L e 8)
    (hh : e.symm half - axis e 0 ∈ L) :
    ∃ g : Orientation, PartialFrame L g 8 ∧ g.symm half ∈ L := by
  let T := (ℝ ∙ axis e 0)ᗮ.reflection
  let g := T.symm.trans e
  have ha (i : Fin 8) : axis g i = T (axis e i) := by simp [g,axis]
  have hb : T (axis e 0) = -axis e 0 :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  refine ⟨g,⟨hf.pos,?_⟩,?_⟩
  · intro i hi
    rw [ha,ha,hb]
    by_cases h : i = 0
    · rw [h,hb,← neg_add]
      exact L.neg_mem hf.double
    have ht : T (axis e i) = axis e i := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,axis_pair,ite_eq_right h]
    rw [ht]
    convert L.sub_mem (hf.mem i hi) hf.double using 1
    abel
  have ht : T (e.symm half - (1/2:ℝ) • axis e 0) = e.symm half - (1/2:ℝ) • axis e 0 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,coord,
      e.apply_symm_apply,real_inner_smul_right,axis_pair,ite_eq_left rfl]
    change 1/2 - 1/2*(1:ℝ) = 0
    ring
  rw [map_sub,map_smul,hb] at ht
  have hu : g.symm half = T (e.symm half) := by simp [g]
  rw [hu,show T (e.symm half) = e.symm half - axis e 0 by
    rw [sub_eq_iff_eq_add.mp ht]; module]
  exact hh

theorem oriented [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L volume = 1) (he : EvenGrid L) (hi : IntegralHull L) :
    ∃ g : Orientation, PartialFrame L g 8 ∧ g.symm half ∈ L := by
  obtain ⟨e,hf⟩ := complete_frame hc he hi
  obtain ⟨y,hy,hm⟩ := shifted hc he hi hf
  rcases half_choice hf hy hm with h|h
  · exact ⟨e,hf,h⟩
  · exact orient hf h


#print axioms orient
#print axioms oriented
end Sharpness.Packing.Frame
