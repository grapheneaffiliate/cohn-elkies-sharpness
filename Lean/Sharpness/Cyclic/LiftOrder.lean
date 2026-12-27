import Sharpness.Cyclic.Units
import Mathlib.Data.ZMod.Units

set_option autoImplicit false
namespace Sharpness.Cyclic

theorem lift_order {n : ℕ} [NeZero n] (x : ZMod n) :
    ∃ u : (ZMod n)ˣ, x = ((n / addOrderOf x : ℕ) : ZMod n) * (u : ZMod n) := by
  obtain ⟨d, hd, y, hy, hx⟩ := ZMod.eq_unit_mul_divisor x
  obtain ⟨u, hu⟩ := hy
  have hn : n ≠ 0 := NeZero.ne n
  have ho : addOrderOf x = n / d := by
    rw [hx, ← hu, unit_mul_addOrder, ZMod.addOrderOf_coe d hn, Nat.gcd_eq_right hd]
  have hdiv : n / (n / d) = d := by
    obtain ⟨k, hk⟩ := hd
    have hd0 : 0 < d := by
      by_contra hc
      have : d = 0 := by omega
      simp [this] at hk
      contradiction
    have hk0 : 0 < k := by
      by_contra hc
      have : k = 0 := by omega
      simp [this] at hk
      contradiction
    rw [hk, Nat.mul_div_cancel_left _ hd0, Nat.mul_div_cancel _ hk0]
  refine ⟨u, ?_⟩
  rw [ho, hdiv, hx, ← hu, mul_comm]

/-- Mixed-prime witness: 8/ gcd(12,8)=2 is a unit modulo 3, not modulo 12;
the unit 5 modulo 12 lifts it. -/
theorem lift_order_witness :
    addOrderOf (8 : ZMod 12) = 3 ∧
    ¬ Nat.Coprime (8 / Nat.gcd 12 8) 12 ∧
    ∃ u : (ZMod 12)ˣ, (u : ZMod 12) = 5 ∧
      (8 : ZMod 12) = ((12 / addOrderOf (8 : ZMod 12) : ℕ) : ZMod 12) * (u : ZMod 12) := by
  have h : addOrderOf (8 : ZMod 12) = 3 := by
    rw [show (8 : ZMod 12) = ((8 : ℕ) : ZMod 12) by rfl, ZMod.addOrderOf_coe 8 (by decide)]
    decide
  refine ⟨h, by decide, ⟨5, 5, by decide, by decide⟩, rfl, ?_⟩
  rw [h]
  decide

theorem lift_zero : ∃ u : (ZMod 12)ˣ,
    (0 : ZMod 12) = ((12 / addOrderOf (0 : ZMod 12) : ℕ) : ZMod 12) * (u : ZMod 12) :=
  lift_order 0

theorem lift_mod_one (x : ZMod 1) : ∃ u : (ZMod 1)ˣ,
    x = ((1 / addOrderOf x : ℕ) : ZMod 1) * (u : ZMod 1) :=
  lift_order x

#print axioms lift_order_witness
#print axioms lift_zero
#print axioms lift_mod_one
#print axioms lift_order
end Sharpness.Cyclic
