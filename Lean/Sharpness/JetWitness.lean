import Sharpness.JetSingle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Nonzero normalized solutions at the two exceptional weights

The coefficients of the discriminant are computed from E₄³ − E₆².
Only the first shift and its quadratic coefficient occur at these weights.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Sharpness.JetRank

def disc (i : ℕ) : ℤ := (pow e4 3 i - pow e6 2 i) / 1728

theorem disc_head : disc 0 = 0 ∧ disc 1 = 1 ∧ disc 2 = -24 := by decide +kernel

noncomputable def p4 (i : ℕ) : ℂ := if i = 0 then -21/5 else -1/120
noncomputable def h4 (_ : ℕ) : ℂ := 1

noncomputable def p12 (i : ℕ) : ℂ :=
  if i = 0 then -3587/910 else if i = 1 then -107/2730 else -1/65520
noncomputable def h12 (i : ℕ) : ℂ := if i = 0 then 1 else 1/156

def test4 (f : Row) : ℤ := -504 * (f 0).1 + 720 * (f 0).2 - (f 1).1

def test12 (f : Row) : ℤ :=
  -258264 * (f 0).1 + 393120 * (f 0).2 - 2568 * (f 1).1 + 2520 * (f 1).2 - (f 2).1

theorem transfer4 (f : Row) (ht : test4 f = 0) : pairing 1 p4 h4 (read f) = 0 := by
  have hc : ((test4 f : ℤ) : ℂ) = 0 := by rw [ht, Int.cast_zero]
  unfold test4 at hc
  push_cast at hc
  norm_num [pairing, Finset.sum_range_succ, p4, h4, read]
  linear_combination (1/120 : ℂ) * hc

theorem transfer12 (f : Row) (ht : test12 f = 0) : pairing 2 p12 h12 (read f) = 0 := by
  have hc : ((test12 f : ℤ) : ℂ) = 0 := by rw [ht, Int.cast_zero]
  unfold test12 at hc
  push_cast at hc
  norm_num [pairing, Finset.sum_range_succ, p12, h12, read]
  linear_combination (1/65520 : ℂ) * hc

theorem witness4 : Single disc 4 1 p4 h4 := by
  intro n a b c ha he
  obtain rfl : n = 0 := by omega
  have h : (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) := by omega
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    apply transfer4 <;> decide +kernel

theorem witness12 : Single disc 12 2 p12 h12 := by
  intro n a b c ha he
  have h : (n = 0 ∧ a = 0 ∧ b = 2 ∧ c = 1) ∨ (n = 0 ∧ a = 1 ∧ b = 0 ∧ c = 2) ∨
      (n = 0 ∧ a = 1 ∧ b = 3 ∧ c = 0) ∨ (n = 0 ∧ a = 2 ∧ b = 1 ∧ c = 1) ∨
      (n = 1 ∧ a = 1 ∧ b = 0 ∧ c = 0) := by omega
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    apply transfer12 <;> decide +kernel

theorem normalized_iff (k : ℕ) (hk : 0 < k) (hm : k%4 = 0) :
    (∃ P H, H 0 = 1 ∧ Single disc k (k/12+1) P H) ↔ k = 4 ∨ k = 12 := by
  constructor
  · rintro ⟨P, H, h0, h⟩
    exact possible_weights disc k P H hk hm h0 (from_single _ _ _ _ _ h)
  · rintro (rfl | rfl)
    · exact ⟨p4, h4, rfl, witness4⟩
    · exact ⟨p12, h12, rfl, witness12⟩

#print axioms disc_head
#print axioms transfer4
#print axioms transfer12
#print axioms witness4
#print axioms witness12
#print axioms normalized_iff

end Sharpness.JetRank
