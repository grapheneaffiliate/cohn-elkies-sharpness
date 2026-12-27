import Sharpness.JetMultiplication

/-!
# A criterion using only unshifted monomials

Multiplication by the discriminant preserves both jet coordinates via
the same linear relation. Induction eliminates every discriminant power
from the tests used in the rank argument.
-/

set_option autoImplicit false

namespace Sharpness.JetRank

theorem lift_shift (δ : Series) (t : ℕ) (f : Row) :
    lift δ t (shift δ f) = lift δ (t+1) f := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (shift δ) ih

theorem lift_relation (t a b c i : ℕ) :
    (1728 : ℤ) • lift disc (t+1) (mono a b c) i =
      lift disc t (mono a (b+3) c) i - lift disc t (mono a b (c+2)) i := by
  have h₁ := lift_add disc t 1728 (fun _ => 0) (shift disc (mono a b c)) i
  have h₂ := lift_add disc t (-1) (mono a (b+3) c) (mono a b (c+2)) i
  simp only [lift_zero, zero_add, lift_shift, mono_relation] at h₁
  simp only [neg_one_smul, ← sub_eq_add_neg] at h₂
  exact h₁.symm.trans h₂

theorem column_relation (t a b c j : ℕ) :
    1728 * column disc (t+1) [⟨1,a,b,c⟩] j =
      column disc t [⟨1,a,b+3,c⟩] j - column disc t [⟨1,a,b,c+2⟩] j := by
  have h := lift_relation t a b c (j/2)
  unfold column read
  split
  · simpa [mono] using congrArg (fun x : ℤ × ℤ => (x.1 : ℂ)) h
  · simpa [mono] using congrArg (fun x : ℤ × ℤ => (x.2 : ℂ)) h

theorem pairing_relation (l : ℕ) (P H : Vector) (t a b c : ℕ) :
    1728 * pairing l P H (column disc (t+1) [⟨1,a,b,c⟩]) =
      pairing l P H (column disc t [⟨1,a,b+3,c⟩]) -
      pairing l P H (column disc t [⟨1,a,b,c+2⟩]) := by
  have h : (fun j => (0 : ℂ) + 1728 * column disc (t+1) [⟨1,a,b,c⟩] j) =
      (fun j => column disc t [⟨1,a,b+3,c⟩] j + (-1) * column disc t [⟨1,a,b,c+2⟩] j) := by
    funext j
    simpa only [zero_add, neg_one_mul, ← sub_eq_add_neg] using column_relation t a b c j
  have h₀ : pairing l P H (fun _ => 0) = 0 := by simp [pairing]
  have e := congrArg (pairing l P H) h
  rwa [pairing_add l P H (fun _ => 0), pairing_add, h₀, zero_add, neg_one_mul,
    ← sub_eq_add_neg] at e

theorem unshifted_iff_single (k l : ℕ) (P H : Vector) :
    (∀ a b c : ℕ, a ≤ 2 → 2*a + 4*b + 6*c = k+2 →
      pairing l P H (column disc 0 [⟨1,a,b,c⟩]) = 0) ↔ Single disc k l P H := by
  constructor
  · intro h t
    induction t with
    | zero =>
      intro a b c ha hw
      exact h a b c ha (by omega)
    | succ t ih =>
      intro a b c ha hw
      have e := pairing_relation l P H t a b c
      rw [ih a (b+3) c ha (by omega), ih a b (c+2) ha (by omega), sub_self] at e
      exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  · intro h a b c ha hw
    exact h 0 a b c ha (by omega)

theorem unshifted_iff (k : ℕ) (hk : 0 < k) (hm : k%4 = 0) :
    (∃ P H : Vector, H 0 = 1 ∧ ∀ a b c : ℕ, a ≤ 2 → 2*a + 4*b + 6*c = k+2 →
      pairing (k/12+1) P H (column disc 0 [⟨1,a,b,c⟩]) = 0) ↔ k = 4 ∨ k = 12 := by
  simp only [unshifted_iff_single, normalized_iff k hk hm]

#print axioms lift_shift
#print axioms lift_relation
#print axioms column_relation
#print axioms pairing_relation
#print axioms unshifted_iff_single
#print axioms unshifted_iff

end Sharpness.JetRank
