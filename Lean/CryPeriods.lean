import CryCommute

/-! A sufficiently small rotation in the group fixes every translation vector. -/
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

def periods (X : Set (Space d)) : Submodule ℤ (Space d) :=
  AddSubgroup.toIntSubmodule
    { carrier := {v | ∀ y, y+v ∈ X ↔ y ∈ X}
      zero_mem' := fun y => by simp
      add_mem' := by
        intro a b
        change (∀ y, y+a ∈ X ↔ y ∈ X) → (∀ y, y+b ∈ X ↔ y ∈ X) →
          ∀ y, y+(a+b) ∈ X ↔ y ∈ X
        intro ha hb y
        rw [← add_assoc,hb,ha]
      neg_mem' := by
        intro a
        change (∀ y, y+a ∈ X ↔ y ∈ X) → ∀ y, y+ -a ∈ X ↔ y ∈ X
        intro ha y
        exact ((ha (y+ -a)).symm.trans (by rw [neg_add_cancel_right])) }

theorem mem_period : x ∈ periods X ↔ ∀ y, y+x ∈ X ↔ y ∈ X := Iff.rfl

theorem period_mem (h₀ : 0 ∈ X) (hp : x ∈ periods X) : x ∈ X := by
  simpa only [zero_add] using (mem_period.mp hp 0).mpr h₀

theorem period_of_symm (hs : Preserves X S) (ho : Trivial S.O) : S.b ∈ periods X := by
  intro y
  simpa only [ho y] using (show S.O y+S.b ∈ X ↔ y ∈ X from hs y)

theorem rotated_period (hs : Preserves X S) (hp : x ∈ periods X) : S.O x ∈ periods X := by
  intro y
  rw [← right_rev S y]
  have he (v : Space d) : S v + S.O x = S (v+x) := by
    change S.O v+S.b+S.O x = S.O (v+x)+S.b
    rw [map_add,add_right_comm]
  rw [he,hs,hs,mem_period.mp hp]

theorem fixed_orthogonal (h : O y = y) (x : Space d) : ⟪O x-x,y⟫ = 0 := by
  rw [inner_sub_left,sub_eq_zero]
  simpa only [h] using O.inner_map_map x y

theorem period_fixed (h : Witness P f X) (h₀ : 0 ∈ X) (hs : Preserves X S)
    (ht : Tilt S.O (1/16)) (hp : x ∈ periods X) : S.O x = x := by
  by_contra hn
  have hall (n : ℕ) : ∃ y ∈ periods X, S.O y ≠ y ∧
      ‖y‖ ≤ err (1/16) n * (16*‖x‖) := by
    induction n with
    | zero => exact ⟨x,hp,hn,by rw [err_zero];linarith⟩
    | succ n ih =>
      obtain ⟨y,hy,hny,hb⟩ := ih
      refine ⟨S.O y-y,(periods X).sub_mem (rotated_period hs hy) hy,fun he => ?_,?_⟩
      · exact hny (sub_eq_zero.mp (inner_self_eq_zero.mp (fixed_orthogonal he y)))
      rw [err_succ]
      linarith only [hb,ht y,norm_nonneg y]
  obtain ⟨n,he⟩ := small_err (16*‖x‖) P.hr
  obtain ⟨y,hy,hny,hb⟩ := hall n
  have hne : y ≠ 0 := by rintro rfl;exact hny (map_zero _)
  have hd : P.r ≤ dist y 0 := h.sep (period_mem h₀ hy) h₀ hne
  rw [dist_zero_right] at hd
  exact he.not_ge (hd.trans hb)

#print axioms period_fixed
end Sharpness.Packing.Horizon.Crystal
