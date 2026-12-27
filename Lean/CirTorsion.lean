import CirResidue

/-! The number of residues killed by K is bounded independently of the modulus. -/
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

variable [NeZero q]

theorem card_res (d q : ℕ) [NeZero q] : Fintype.card (Residues d q) = q^d := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem card_torsion (d q K : ℕ) [NeZero q] (hK : 0 < K) :
    Fintype.card {u : Residues d q // K • u = 0} ≤ K^d := by
  let W := {u : Residues d q // K • u = 0}
  have hq := NeZero.pos q
  have hd (u : W) (i : Fin d) : q ∣ K*(u.val i).val := by
    have h := congrFun u.property i
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul]
    exact h
  let g (u : W) (i : Fin d) : Fin K := ⟨K*(u.val i).val/q,by
    rw [Nat.div_lt_iff_lt_mul hq]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hK⟩
  have hi : Function.Injective g := by
    intro u v he
    apply Subtype.ext
    funext i
    have he' : K*(u.val i).val/q = K*(v.val i).val/q := congrArg Fin.val (congrFun he i)
    have hmul := congrArg (· * q) he'
    rw [Nat.div_mul_cancel (hd u i),Nat.div_mul_cancel (hd v i)] at hmul
    exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hK hmul)
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective g hi

#print axioms card_res
#print axioms card_torsion
end Sharpness.Packing.Periodic.Circle
