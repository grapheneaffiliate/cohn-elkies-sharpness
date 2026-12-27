import CirForm

/-! The derivative divisor as the positive generator of a subgroup of the integers. -/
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

def derivativeGroup (L : Submodule ℤ (Space d)) (a : ℝ) (x : Space d) (m : ℕ) :
    AddSubgroup ℤ where
  carrier := {k | ∃ y ∈ L, Multiple m (k - Bval a x y)}
  zero_mem' := ⟨0,L.zero_mem,0,by simp [Bval]⟩
  add_mem' := by
    rintro u v ⟨y,hy,k,hk⟩ ⟨z,hz,l,hl⟩
    refine ⟨y+z,L.add_mem hy hz,k+l,?_⟩
    rw [B_comm,B_add,B_comm _ y,B_comm _ z]
    push_cast
    linarith
  neg_mem' := by
    rintro u ⟨y,hy,k,hk⟩
    refine ⟨-y,L.neg_mem hy,-k,?_⟩
    rw [Int.cast_neg,Int.cast_neg,Bval,inner_neg_right]
    rw [Bval] at hk
    linarith

structure Content (L : Submodule ℤ (Space d)) (a : ℝ) (x : Space d) (m g : ℕ) : Prop where
  pos : 0 < g
  dvd : g ∣ m
  all : ∀ y ∈ L, Multiple g (Bval a x y)
  some : ∃ y ∈ L, Multiple m ((g:ℝ)-Bval a x y)

theorem content_exists (hf : Form L a) (hx : x ∈ L) (hm : 0 < m) :
    ∃ g : ℕ, Content L a x m g := by
  let S := derivativeGroup L a x m
  obtain ⟨i,hi⟩ := S.isAddCyclic_iff_exists_zmultiples_eq.mp inferInstance
  let g := i.natAbs
  have hS : AddSubgroup.zmultiples (g:ℤ) = S := (Int.zmultiples_natAbs i).trans hi
  have hd : g ∣ m := by
    have he : (m:ℤ) ∈ S := ⟨0,L.zero_mem,1,by simp [Bval]⟩
    rw [← hS,Int.mem_zmultiples_iff] at he
    exact_mod_cast he
  refine ⟨g,Nat.pos_of_dvd_of_pos hd hm,hd,?_,?_⟩
  · intro y hy
    obtain ⟨k,hk⟩ := hf.pair hx hy
    have he : k ∈ S := ⟨y,hy,0,by simp [hk]⟩
    rwa [hk,multiple_int,← Int.mem_zmultiples_iff,hS]
  have he : (g:ℤ) ∈ S := by rw [← hS,Int.mem_zmultiples_iff]
  obtain ⟨y,hy,h⟩ := he
  exact ⟨y,hy,by rwa [Int.cast_natCast] at h⟩

#print axioms content_exists
end Sharpness.Packing.Periodic.Circle
