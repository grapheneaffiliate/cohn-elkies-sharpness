import CirValues
import Sharpness.Mesh

/-! Sequences in squared length, grouped into blocks with a controlled first gap. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

variable {Z V : ℝ → Prop} {u : ℕ → ℝ} {D H : ℝ}

inductive Chain (Z : ℝ → Prop) (A : ℝ) (x : ℝ) : ℝ → Prop
  | start (hx : Z x) : Chain Z A x x
  | push {y z : ℝ} (s : Chain Z A x y) (lt : y < z) (gap : z ≤ y+A) (hz : Z z) :
      Chain Z A x z

theorem Chain.ends (h : Chain Z A a b) : Z a ∧ Z b ∧ a ≤ b := by
  induction h with
  | start h => exact ⟨h,h,le_rfl⟩
  | push _ lt _ hz ih => exact ⟨ih.1,hz,ih.2.2.trans lt.le⟩

structure Blocks (Z : ℝ → Prop) (A D : ℝ) : Prop where
  pos : 0 < D
  gap : D ≤ A
  partition : ∃ (H : ℝ) (u : ℕ → ℝ), 0 < H ∧ Mesh u H ∧
    ∀ i, Z (u i) ∧ ∃ t, u i < t ∧ t ≤ u i+D ∧ Chain Z A t (u (i+1))

structure Pattern (Z : ℝ → Prop) (A D : ℝ)  : Prop extends Blocks Z A D where
  fine : ∃ u : ℕ → ℝ, Mesh u A ∧ ∀ i, Z (u i)

theorem Pattern.single (hD : 0 < D) (hDA : D ≤ A) (hu : Mesh u D)
    (hz : ∀ i, Z (u i)) : Pattern Z A D := by
  refine ⟨⟨hD,hDA,D,u,hD,hu,fun i => ⟨hz i,_,hu.strict (Nat.lt_succ_self i),
    hu.gap i,.start (hz _)⟩⟩,u,⟨hu.first,hu.strict,hu.unbounded,?_⟩,hz⟩
  exact fun i => (hu.gap i).trans (by gcongr)

theorem mesh_of_increments (ha : 0 < a) (h0 : 0 < u 0)
    (h : ∀ i, u i + a ≤ u (i+1) ∧ u (i+1) ≤ u i + A) : Mesh u A := by
  have he (i : ℕ) : (i:ℝ)*a ≤ u i := by
    induction i with
    | zero => simpa using h0.le
    | succ i ih => rw [Nat.cast_succ,add_mul,one_mul]; exact (add_le_add_left ih _).trans (h i).1
  refine ⟨h0,strictMono_nat_of_lt_succ (fun i => lt_of_lt_of_le
    (lt_add_of_pos_right _ ha) (h i).1),?_,fun i => (h i).2⟩
  intro x
  obtain ⟨i,hi⟩ := exists_nat_gt (x/a)
  exact ⟨i,((div_lt_iff₀ ha).mp hi).le.trans (he i)⟩

theorem linear_mesh (ha : 0 < a) (hb : 0 < b) : Mesh (fun i : ℕ => a + b*i) b := by
  apply mesh_of_increments hb (by simpa)
  intro i
  simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_assoc,le_refl,and_self]

#print axioms Chain.ends
#print axioms Pattern.single
#print axioms mesh_of_increments
#print axioms linear_mesh
end Sharpness.Packing.Periodic.Circle
