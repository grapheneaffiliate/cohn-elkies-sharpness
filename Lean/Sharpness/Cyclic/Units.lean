import Sharpness.Cyclic.Gap
import Mathlib.Analysis.Fourier.ZMod

set_option autoImplicit false
namespace Sharpness.Cyclic

theorem dft_eq_mathlib {n : ℕ} [NeZero n] (w : ZMod n → ℝ) (j : ZMod n) :
    dft n w j = ZMod.dft (fun x => (w x : ℂ)) j := by
  classical
  rw [dft, ZMod.dft_apply]
  apply Finset.sum_congr rfl
  intro x _
  have hcast : (↑(-(j.val * x.val : ℤ)) : ZMod n) = -(x * j) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
  have hchar := ZMod.stdAddChar_coe (N := n) (-(j.val * x.val : ℤ))
  rw [hcast] at hchar
  rw [hchar, smul_eq_mul, mul_comm]
  congr 1
  push_cast
  ring_nf

theorem unit_mul_addOrder {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (x : ZMod n) :
    addOrderOf (↑u * x) = addOrderOf x := by
  let f : ZMod n →+ ZMod n := AddMonoidHom.mulLeft (↑u : ZMod n)
  have hf : Function.Injective f := u.mulLeft.injective
  exact addOrderOf_injective f hf x

theorem unit_dft {n : ℕ} [NeZero n] (w : ZMod n → ℝ) (u : (ZMod n)ˣ) (j : ZMod n) :
    dft n (fun x => w (↑u * x)) j = dft n w (↑u⁻¹ * j) := by
  rw [dft_eq_mathlib, dft_eq_mathlib]
  exact ZMod.dft_comp_unitMul (fun x => (w x : ℂ)) u j

theorem unit_support_order {n M : ℕ} [NeZero n] (w : ZMod n → ℝ)
    (u : (ZMod n)ˣ) (h : ∀ j, dft n w j ≠ 0 → addOrderOf j ≤ M) :
    ∀ j, dft n (fun x => w (↑u * x)) j ≠ 0 → addOrderOf j ≤ M := by
  intro j hj
  rw [unit_dft] at hj
  simpa only [unit_mul_addOrder] using h _ hj

/-- A nontrivial multiplier in a five-element cyclic group. -/
theorem unit_order_witness :
    let u : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    addOrderOf (↑u * (1 : ZMod 5)) = addOrderOf (1 : ZMod 5) :=
  unit_mul_addOrder _ _

/-- The incorrect claim that an arbitrary unit multiplier sends every
element to order one is false. -/
theorem bad_unit_order_false :
    let u : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    addOrderOf (↑u * (1 : ZMod 5)) ≠ 1 := by
  dsimp
  rw [mul_one, AddMonoid.addOrderOf_eq_one_iff]
  decide

#print axioms unit_order_witness
#print axioms bad_unit_order_false
#print axioms dft_eq_mathlib
#print axioms unit_mul_addOrder
#print axioms unit_dft
#print axioms unit_support_order

end Sharpness.Cyclic
