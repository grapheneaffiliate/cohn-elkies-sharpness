import PerSlice

/-! Simultaneous maximal-order points for the two positive slices. -/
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

open Rigid
variable {P : Params} {n m q N : ℕ}

variable [NeZero n] {e : Space d} {D E : ℕ}

def Selected (n D E : ℕ) [NeZero n] (X : Set (Space d)) (e w : Space d) : Prop :=
  0 < D ∧ D ∣ n ∧ ∃ x, Slice n E X x e ∧ addOrderOf (coord n ⟪w,x⟫) = D

theorem Reps.paired [DiscreteTopology L] [IsZLattice ℝ L]
    (h : Reps (mult L n) X s) (hl : hullZ X ≤ L) (h₀ : 0 ∈ X)
    (he : e ∈ L) (hw : w ∈ dual L) :
    ∃ D E, Selected n D E (differences X) e w ∧
      Selected n E D (live L s n) w e := by
  obtain ⟨x,hx,hD⟩ := max_order (fun y => coord n ⟪w,y⟫)
    (show (differences X).Nonempty from ⟨0,(h.space_support hl h₀).zero⟩)
  obtain ⟨u,hu,hE⟩ := max_order (fun y => coord n ⟪e,y⟫)
    (show (live L s n).Nonempty from ⟨0,(h.freq_support hl h₀).zero⟩)
  have hd := Slices.orderDvd (coord n ⟪w,x⟫)
  have hf := Slices.orderDvd (coord n ⟪e,u⟫)
  have hd' := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have hf' := Nat.pos_of_dvd_of_pos hf (NeZero.pos n)
  exact ⟨_,_,⟨hd',hd,x,h.left_slice hl h₀ he hx hf' hf hE,rfl⟩,
    hf',hf,u,h.right_slice hl hw hu hd' hd hD,rfl⟩

theorem Selected.lift (h : Selected n D E X e w) :
    ∃ (x : Space d) (u : (ZMod n)ˣ) (F : ZMod n → ℝ),
      x ∈ X ∧ coord n ⟪w,x⟫ = ↑(n/D)*↑u ∧ F 0 ≠ 0 ∧ Cyclic.GapResult F E ∧
      ∀ j : ZMod n, F j ≠ 0 → x+(↑u⁻¹*j : ZMod n).val • e ∈ X := by
  obtain ⟨_,_,x,⟨hx,hf⟩,rfl⟩ := h
  obtain ⟨u,hu⟩ := Cyclic.lift_order (coord n ⟪w,x⟫)
  obtain ⟨F,hF,hg,hh⟩ := hf u⁻¹
  exact ⟨x,u,F,hx,hu,hF,hg,hh⟩

#print axioms Reps.paired
#print axioms Selected.lift
end Sharpness.Packing.Periodic
