/-
Sharpness.Cyclic.Verify
=======================

Audit file: `#print axioms` for every exported theorem, one positive instance,
and one negative mutation (the gap bound `M` cannot be improved to `M - 1`).
-/
import Sharpness.Cyclic.Gap

set_option autoImplicit false

namespace Sharpness.Cyclic

open Real Finset

/-! ### Positive instance -/

/-- Positive instance of the hypothesis set: `M = n` is always admissible, since
every additive order in `ZMod n` divides `n`.  The gap theorem then says that
any window of `n` consecutive residues meets the support. -/
theorem exists_support_in_window_card {n : ℕ} [NeZero n] {w : ZMod n → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (hwne : ∃ x, w x ≠ 0) (a : ZMod n) :
    ∃ i ∈ Finset.Icc 1 n, w (a + (i : ZMod n)) ≠ 0 := by
  have hcard : Fintype.card (ZMod n) = n := ZMod.card n
  refine exists_support_in_window (Nat.pos_of_ne_zero (NeZero.ne n)) dvd_rfl hw0 hwne ?_ a
  intro j _
  have h := addOrderOf_dvd_card (G := ZMod n) (x := j)
  rw [hcard] at h
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) h

/-- Concrete positive instance: a single atom at `0` in `ZMod 4`. -/
example (a : ZMod 4) :
    ∃ i ∈ Finset.Icc (1 : ℕ) 4,
      (if a + (i : ZMod 4) = 0 then (1 : ℝ) else 0) ≠ 0 :=
  exists_support_in_window_card (w := fun x : ZMod 4 => if x = 0 then (1 : ℝ) else 0)
    (fun x => by by_cases h : x = 0 <;> simp [h]) ⟨0, by norm_num⟩ a

/-! ### Negative mutation -/

/-- **Sharpness of the gap bound**: the window length `M` cannot be replaced by
`M - 1`.  Witness: `n = 2`, `M = 2`, `w = 1_{0}`; the frequency-order hypothesis
holds for `M = 2` since every additive order in `ZMod 2` divides `2`, yet the
window `{a+1}` of length `M - 1 = 1` misses the support for `a = 0`. -/
theorem gap_bound_not_improvable :
    ∃ w : ZMod 2 → ℝ, (∀ x, 0 ≤ w x) ∧ (∃ x, w x ≠ 0) ∧
      (∀ j : ZMod 2, dft 2 w j ≠ 0 → addOrderOf j ≤ 2) ∧
      ¬ (∀ a : ZMod 2, ∃ i ∈ Finset.Icc (1 : ℕ) (2 - 1), w (a + (i : ZMod 2)) ≠ 0) := by
  refine ⟨fun x => if x = 0 then (1 : ℝ) else 0, fun x => by by_cases h : x = 0 <;> simp [h],
    ⟨0, by norm_num⟩, ?_, ?_⟩
  · intro j _
    have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    have h := addOrderOf_dvd_card (G := ZMod 2) (x := j)
    rw [hcard] at h
    exact Nat.le_of_dvd (by norm_num) h
  · intro hall
    obtain ⟨i, hi, hne⟩ := hall 0
    have hi1 : i = 1 := by
      have := Finset.mem_Icc.1 hi; omega
    subst hi1
    apply hne
    have h1 : (0 : ZMod 2) + ((1 : ℕ) : ZMod 2) = 1 := by norm_num
    rw [h1]
    norm_num [show (1 : ZMod 2) ≠ 0 by decide]

/-! ### Axiom audit -/

#print axioms two_mul_cos_sub_cos_mul_testPoly
#print axioms two_mul_cos_sub_cos_mul_testPoly_eq
#print axioms testPoly_nonpos_of_cos_le
#print axioms testPoly_neg_of_cos_lt
#print axioms M_lt_addOrderOf
#print axioms dft_low_modes_eq_zero
#print axioms testPoly_quadrature
#print axioms cos_beta_lt_cos_pi_div
#print axioms cos_s_mul_beta_ne_neg_one
#print axioms testPoly_neg_at_support
#print axioms exists_support_in_window
#print axioms exists_support_in_window_card
#print axioms gap_bound_not_improvable

end Sharpness.Cyclic
