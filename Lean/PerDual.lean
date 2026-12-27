import CryRegular
import Sharpness.CEPoisson
import Sharpness.CEGaussian

/-! Reciprocal bases in the real coordinate model. -/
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

def dual (L : Submodule ℤ (Space d)) : Submodule ℤ (Space d) where
  carrier := {x | ∀ y ∈ L, ∃ n : ℤ, ⟪x,y⟫ = n}
  zero_mem' := fun _ _ => ⟨0,by simp⟩
  add_mem' := by
    intro x y
    change (∀ v ∈ L, ∃ m : ℤ, ⟪x,v⟫ = m) → (∀ v ∈ L, ∃ m : ℤ, ⟪y,v⟫ = m) →
      ∀ v ∈ L, ∃ m : ℤ, ⟪x+y,v⟫ = m
    intro hx hy v hv
    obtain ⟨i,hi⟩ := hx v hv
    obtain ⟨j,hj⟩ := hy v hv
    exact ⟨i+j,by rw [inner_add_left,hi,hj,Int.cast_add]⟩
  smul_mem' := by
    intro n x
    change (∀ v ∈ L, ∃ m : ℤ, ⟪x,v⟫ = m) → ∀ v ∈ L, ∃ m : ℤ, ⟪n • x,v⟫ = m
    intro hx v hv
    obtain ⟨i,hi⟩ := hx v hv
    exact ⟨n*i,by rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,hi,Int.cast_mul]⟩

theorem dual_pair (hx : x ∈ dual L) (hy : y ∈ L) : ∃ m : ℤ, ⟪x,y⟫ = m := hx y hy

theorem dual_rev (hx : x ∈ L) (hy : y ∈ dual L) : ∃ m : ℤ, ⟪x,y⟫ = m := by
  rw [real_inner_comm]
  exact dual_pair hy hx

abbrev lattice (B : Basis (Fin d) ℝ (Space d)) := Submodule.span ℤ (Set.range B)

theorem gen (B : Basis (Fin d) ℝ (Space d)) (i : Fin d) : B i ∈ lattice B :=
  Submodule.subset_span ⟨i,rfl⟩

def reciprocal (B : Basis (Fin d) ℝ (Space d)) : Basis (Fin d) ℝ (Space d) :=
  B.dualBasis.map (LinearMap.toContinuousLinearMap.trans
    (InnerProductSpace.toDual ℝ (Space d)).symm.toLinearEquiv)

theorem reciprocal_apply (B : Basis (Fin d) ℝ (Space d)) (i : Fin d) (x : Space d) :
    ⟪reciprocal B i,x⟫ = B.repr x i := by
  change ⟪(InnerProductSpace.toDual ℝ (Space d)).symm
    (B.dualBasis i).toContinuousLinearMap,x⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]
  exact B.dualBasis_apply i x

theorem reciprocal_pair (B : Basis (Fin d) ℝ (Space d)) (i j : Fin d) :
    ⟪reciprocal B i,B j⟫ = if i = j then 1 else 0 := by
  rw [reciprocal_apply,B.repr_self,Finsupp.single_apply,eq_comm]

theorem reciprocal_twice (B : Basis (Fin d) ℝ (Space d)) :
    reciprocal (reciprocal B) = B := by
  ext1 i
  apply ext_inner_right ℝ
  intro x
  rw [← (reciprocal B).sum_repr x,_root_.inner_sum,_root_.inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right,real_inner_smul_right,reciprocal_pair,
    real_inner_comm (reciprocal B j),reciprocal_pair]
  simp only [eq_comm (a:=j)]

#print axioms reciprocal_apply
#print axioms reciprocal_twice
end Sharpness.Packing.Periodic
