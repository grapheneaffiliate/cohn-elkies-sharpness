import Sharpness.Grouping
import Mathlib.Tactic.NormNum

/-!
# A two-point motif with cancellation and a positive spectral coefficient
-/

set_option autoImplicit false

namespace Sharpness.Motif

theorem binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h x

noncomputable def signChar : AddChar (ZMod 2) ℂ where
  toFun t := if t = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro x y
    rcases binary x with rfl | rfl <;> rcases binary y with rfl | rfl <;>
      simp [show (1:ZMod 2) + 1 = 0 by decide, show (1:ZMod 2) ≠ 0 by decide]

theorem signChar_injective : Function.Injective signChar := by
  intro x y
  rcases binary x with rfl | rfl <;> rcases binary y with rfl | rfl <;>
    norm_num [signChar, show (1:ZMod 2) ≠ 0 by decide]

def sample : Finset (H 2 1) := {(0,0,0), (0,1,0)}

theorem sample_card : sample.card = 2 := by decide

theorem sample_positive :
    correlation sample (0,1,0) = 2 ∧ spectrum signChar sample (1,0,0) = 4 := by
  constructor
  · rw [correlation_count, show (sample.filter fun x => x-(0,1,0) ∈ sample).card = 2 by decide]
    norm_num
  · rw [spectrum_square]
    norm_num [sample, pair, dot, show (0:ZMod 2) ≠ 1 by decide]

theorem sample_cancellation : spectrum signChar sample (0,1,0) = 0 := by
  rw [spectrum_square]
  norm_num [sample, pair, dot, show (0:ZMod 2) ≠ 1 by decide, signChar]

theorem sample_inverse :
    (correlation sample (0,1,0) : ℂ) = (Fintype.card (H 2 1) : ℂ)⁻¹ *
      ∑ u : H 2 1, signChar (pair (0,1,0) u) * (spectrum signChar sample u : ℂ) :=
  inverse signChar signChar_injective sample _

#print axioms binary
#print axioms signChar_injective
#print axioms sample_card
#print axioms sample_positive
#print axioms sample_cancellation
#print axioms sample_inverse

end Sharpness.Motif
