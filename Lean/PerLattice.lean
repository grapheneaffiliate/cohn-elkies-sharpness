import PerDual

/-! Duality and discreteness without a determinant restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

theorem dual_mem_basis : x ∈ dual (lattice B) ↔ ∀ i, ∃ n : ℤ, ⟪x,B i⟫ = n := by
  refine ⟨fun hx i => dual_pair hx (gen B i),fun h y hy => ?_⟩
  refine Submodule.span_induction (R:=ℤ) (s:=Set.range B)
    (p:=fun v _ => ∃ n : ℤ, ⟪x,v⟫ = n) ?_ ⟨0,by simp⟩ ?_ ?_ hy
  · rintro _ ⟨i,rfl⟩
    exact h i
  · rintro u v _ _ ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨i+j,by rw [inner_add_right,hi,hj,Int.cast_add]⟩
  rintro n v _ ⟨i,hi⟩
  exact ⟨n*i,by rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,hi,Int.cast_mul]⟩

theorem lattice_mem : x ∈ lattice B ↔ ∀ i, ∃ n : ℤ, B.repr x i = n := by
  rw [lattice,B.mem_span_iff_repr_mem ℤ]
  exact forall_congr' fun i => exists_congr fun n => eq_comm

theorem dual_lattice (B : Basis (Fin d) ℝ (Space d)) :
    dual (lattice B) = lattice (reciprocal B) := by
  ext x
  rw [dual_mem_basis,lattice_mem]
  refine forall_congr' fun i => exists_congr fun n => ?_
  rw [← reciprocal_apply,reciprocal_twice,real_inner_comm]

instance dual_discrete (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (dual L) := by
  obtain ⟨B,rfl⟩ := lattice_frame L
  rw [show dual (Submodule.span ℤ (Set.range B)) = _ from dual_lattice B]
  infer_instance

instance dual_full (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (dual L) := by
  constructor
  obtain ⟨B,rfl⟩ := lattice_frame L
  rw [show dual (Submodule.span ℤ (Set.range B)) = _ from dual_lattice B]
  exact IsZLattice.span_top (K:=ℝ) (L:=lattice (reciprocal B))

theorem dual_dual (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L] :
    dual (dual L) = L := by
  obtain ⟨B,rfl⟩ := lattice_frame L
  change dual (dual (lattice B)) = lattice B
  rw [dual_lattice,dual_lattice,reciprocal_twice]

#print axioms dual_lattice
#print axioms dual_dual
end Sharpness.Packing.Periodic
