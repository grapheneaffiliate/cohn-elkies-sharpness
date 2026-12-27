import Sharpness.JetShift
import Mathlib.Tactic.Ring

/-!
# Surjectivity over the complex numbers

Interleave the value and partial derivative coordinates, stopping after
the last value. A realization is a finite complex linear combination of
valid rows. We construct one for every target, one coordinate at a time.
-/

set_option autoImplicit false

namespace Sharpness.JetRank

abbrev Vector := ℕ → ℂ

def read (f : Row) (j : ℕ) : ℂ :=
  if j%2 = 0 then ((f (j/2)).1 : ℂ) else ((f (j/2)).2 : ℂ)

def column (δ : Series) (n : ℕ) (p : List Term) : Vector :=
  read (lift δ n (combine p))

inductive Realized (δ : Series) (k : ℕ) : Vector → Prop
  | zero : Realized δ k (fun _ => 0)
  | step {y : Vector} {n : ℕ} {p : List Term} (c : ℂ) (hy : Realized δ k y)
      (hv : Valid k n p) : Realized δ k (fun j => y j + c * column δ n p j)

theorem leading_column (i : ℕ) {f : Row}
    (h : Leading (i/2) (decide (i%2 ≠ 0)) f) :
    (∀ j < i, read f j = 0) ∧ read f i ≠ 0 := by
  constructor
  · intro j hj
    by_cases hlt : j/2 < i/2
    · have hz : f (j/2) = 0 := h.1 ⟨_, hlt⟩
      simp [read, hz]
    · have hi : i%2 ≠ 0 := by omega
      have h0 : (f (i/2)).1 = 0 := by
        have hp := h.2
        simp [hi] at hp
        exact hp.1
      simp [read, show j%2 = 0 by omega, show j/2 = i/2 by omega, h0]
  · have hp := h.2
    by_cases hi : i%2 = 0
    · simp [hi] at hp
      simpa [read, hi] using hp
    · simp [hi] at hp
      simpa [read, hi] using hp.2

theorem pivot_column {δ : Series} {k l : ℕ} (h : Full δ k l)
    (i : ℕ) (hi : i < 2*l+1) :
    ∃ n p, Valid k n p ∧ (∀ j < i, column δ n p j = 0) ∧ column δ n p i ≠ 0 := by
  have hp : Pivot δ k (i/2) (decide (i%2 ≠ 0)) := by
    by_cases hm : i%2 = 0
    · simpa [hm] using h.1 (i/2) (by omega)
    · simpa [hm] using h.2 (i/2) (by omega)
  obtain ⟨n, p, hv, hf⟩ := hp
  exact ⟨n, p, hv, leading_column i hf⟩

theorem interpolate {δ : Series} {k l : ℕ} (h : Full δ k l) (target : Vector)
    (m : ℕ) (hm : m ≤ 2*l+1) :
    ∃ y, Realized δ k y ∧ ∀ j < m, y j = target j := by
  induction m with
  | zero => exact ⟨_, .zero, by intro j hj; omega⟩
  | succ m ih =>
    obtain ⟨y, hy, he⟩ := ih (by omega)
    obtain ⟨n, p, hv, h0, hn⟩ := pivot_column h m (by omega)
    let c := (target m - y m) / column δ n p m
    refine ⟨_, Realized.step c hy hv, ?_⟩
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [h0 j hj, mul_zero, add_zero]
      exact he j hj
    · dsimp [c]
      rw [div_mul_cancel₀ _ hn]
      ring

theorem onto {δ : Series} {k l : ℕ} (h : Full δ k l) (Q R : Vector) :
    ∃ y, Realized δ k y ∧ (∀ i ≤ l, y (2*i) = Q i) ∧ (∀ i < l, y (2*i+1) = R i) := by
  obtain ⟨y, hy, hp⟩ := interpolate h
    (fun j => if j%2 = 0 then Q (j/2) else R (j/2)) (2*l+1) le_rfl
  refine ⟨y, hy, ?_, ?_⟩
  · intro i hi
    rw [hp _ (by omega), ite_eq_left (by omega), show 2*i/2 = i by omega]
  · intro i hi
    rw [hp _ (by omega), ite_eq_right (by omega), show (2*i+1)/2 = i by omega]

#print axioms leading_column
#print axioms pivot_column
#print axioms interpolate
#print axioms onto

end Sharpness.JetRank
