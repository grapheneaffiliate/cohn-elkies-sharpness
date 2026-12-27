import CryHull

/-! Realization of additive images of a Gram matrix by continuous operators on the real space. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon.Crystal
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {S T G : Motion d} {U V : Orth d} {K : ℝ}

open Module

theorem lattice_frame (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin d) ℝ (Space d), Submodule.span ℤ (Set.range b) = L := by
  have hd : finrank ℤ L = d := by rw [ZLattice.rank ℝ L];simp [Space]
  let b := finBasisOfFinrankEq ℤ L hd
  exact ⟨b.ofZLatticeBasis ℝ L,b.ofZLatticeBasis_span ℝ L⟩

theorem realize_matrix (b : Basis (Fin d) ℝ (Space d)) (g : Fin d → Fin d → ℝ) :
    ∃ M : Op d, ∀ i j, ⟪M (b i), b j⟫ = g i j := by
  let D := InnerProductSpace.toDual ℝ (Space d)
  let u (i : Fin d) := D.symm (b.constr ℝ (g i)).toContinuousLinearMap
  refine ⟨(b.constr ℝ u).toContinuousLinearMap,fun i j => ?_⟩
  change ⟪b.constr ℝ u (b i), b j⟫ = _
  rw [b.constr_basis]
  unfold u D
  rw [InnerProductSpace.toDual_symm_apply]
  exact b.constr_basis ℝ (g i) j

theorem realize_gram (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]
    (g : ℝ →+ ℝ) :
    ∃ M : Op d, ∀ x ∈ L, ∀ y ∈ L, ⟪M x,y⟫ = g ⟪x,y⟫ := by
  obtain ⟨b,hb⟩ := lattice_frame L
  obtain ⟨M,hM⟩ := realize_matrix b (fun i j => g ⟪b i,b j⟫)
  refine ⟨M,fun x hx y hy => ?_⟩
  rw [← hb] at hx hy
  refine Submodule.span_induction₂ (R:=ℤ) (s:=Set.range b) (t:=Set.range b)
    (p:=fun u v _ _ => ⟪M u,v⟫ = g ⟪u,v⟫) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact hM i j
  · simp
  · simp
  · intro u v w _ _ _ hu hv
    rw [map_add,inner_add_left,inner_add_left,map_add,hu,hv]
  · intro u v w _ _ _ hu hv
    rw [inner_add_right,inner_add_right,map_add,hu,hv]
  · intro n u v _ _ he
    rw [← Int.cast_smul_eq_zsmul ℝ,map_smul,real_inner_smul_left,real_inner_smul_left,he,
      ← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul]
  intro n u v _ _ he
  rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,real_inner_smul_right,he,
    ← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul]

#print axioms realize_gram
end Sharpness.Packing.Horizon.Crystal
