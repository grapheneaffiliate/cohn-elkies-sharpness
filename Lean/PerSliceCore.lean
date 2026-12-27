import PerPoint
import PerBeam
import PerPower

/-! Cyclic slices with an order cutoff. -/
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

def Slice (n m : ℕ) [NeZero n] (X : Set (Space d)) (x e : Space d) : Prop :=
  x ∈ X ∧ ∀ u : (ZMod n)ˣ, ∃ F : ZMod n → ℝ, F 0 ≠ 0 ∧ Cyclic.GapResult F m ∧
    ∀ j : ZMod n, F j ≠ 0 → x+(↑u*j : ZMod n).val • e ∈ X

theorem make_slice (hx : x ∈ X) (hm : 0 < m) (hd : m ∣ n)
    (F : ZMod n → ℝ) (hf : F 0 ≠ 0) (hp : ∀ j, 0 ≤ F j)
    (ho : ∀ j, ZMod.dft (fun y => (F y : ℂ)) j ≠ 0 → addOrderOf j ≤ m)
    (hs : ∀ j : ZMod n, F j ≠ 0 → x+j.val • y ∈ X) :
    Slice n m X x y := by
  refine ⟨hx,fun u => ⟨fun j => F (↑u*j),?_,Cyclic.cyclic (w:=F) hm hd hp ⟨0,hf⟩ ho u,?_⟩⟩
  · simpa only [mul_zero] using hf
  exact fun j => hs _

#print axioms make_slice
end Sharpness.Packing.Periodic
