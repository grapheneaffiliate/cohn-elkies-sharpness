import PerSliceCore

/-! Two finite positive slices with reciprocal order cutoffs. -/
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

variable [NeZero n]
set_option maxHeartbeats 82000
variable {e u : Space d}

theorem Reps.left_slice [DiscreteTopology L] [IsZLattice ℝ L]
    (h : Reps (mult L n) X s) (hl : hullZ X ≤ L) (h₀ : 0 ∈ X) (he : e ∈ L)
    (hx : x ∈ differences X) (hm : 0 < m) (hd : m ∣ n)
    (ho : ∀ y ∈ live L s n, addOrderOf (coord n ⟪e,y⟫) ≤ m) :
    Slice n m (differences X) x e := by
  obtain ⟨p,hp,z,hz,rfl⟩ := hx
  obtain ⟨φ,hφ⟩ := h.bump hl h₀
  let f (j : ZMod n) := bit X (p+j.val • e)
  have hv : f 0 ≠ 0 := by
    unfold f
    rw [ZMod.val_zero,zero_smul,add_zero]
    exact bit_ne.mpr hp
  have hs (j : ZMod n) (hj : ZMod.dft (fun y => (f y : ℂ)) j ≠ 0) :
      addOrderOf j ≤ m := by
    apply le_of_not_gt
    intro hh
    apply hj
    have h' (y : ZMod n) : (f y : ℂ) = sample (mult L n) s φ (-(p+y.val • e)) :=
      (hφ _ (L.add_mem (hl (in_hull h₀ hp)) (L.smul_of_tower_mem y.val he))).symm
    rw [funext h']
    exact beam s φ p he ho j hh
  have hb (y : ZMod n) : 0 ≤ f y := by
    unfold f bit
    split
    · exact zero_le_one
    exact le_rfl
  refine make_slice (x:=p-z) (y:=e) (X:=differences X) ⟨p,hp,z,hz,rfl⟩ hm hd f hv hb hs ?_
  intro j hj
  exact ⟨p+j.val • e,bit_ne.mp hj,z,hz,by abel⟩

theorem Reps.right_slice (h : Reps (mult L n) X s) (hl : hullZ X ≤ L)
    (hw : w ∈ dual L) (hu : u ∈ live L s n)
    (hm : 0 < m) (hd : m ∣ n)
    (ho : ∀ y ∈ differences X, addOrderOf (coord n ⟪w,y⟫) ≤ m) :
    Slice n m (live L s n) u w := by
  let f (j : ZMod n) := power s (part n (u+j.val • w))
  have hv : f 0 ≠ 0 := by
    unfold f power
    rw [ZMod.val_zero,zero_smul,add_zero]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.2)
  have hs (j : ZMod n) (hj : ZMod.dft (fun y => (f y : ℂ)) j ≠ 0) :
      addOrderOf j ≤ m := le_of_not_gt fun hh => hj (h.power_dft (u:=u) hl hw ho j hh)
  have hb (j : ZMod n) : 0 ≤ f j := sq_nonneg _
  refine make_slice hu hm hd f hv hb hs ?_
  intro j hj
  refine ⟨(dual L).add_mem hu.1 ((dual L).smul_of_tower_mem j.val hw),?_⟩
  intro h'
  apply hj
  unfold f power
  rw [h',norm_zero,zero_pow (by decide : 2 ≠ 0)]

#print axioms Reps.left_slice
#print axioms Reps.right_slice
end Sharpness.Packing.Periodic
