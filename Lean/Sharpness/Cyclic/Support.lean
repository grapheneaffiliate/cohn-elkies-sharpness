import Sharpness.Cyclic.Rigidity

/-!
# Support containment for the equality case of Lemma cyclic

With a gap of `M - 1` zeros after `a`, every support point
of `w` lies in the coset `a + M ℤ/nℤ`. Derived from `support_dvd_of_gap`; the case
`n = M` (one block) is handled directly.
-/

namespace Sharpness.Cyclic

set_option autoImplicit false
theorem support_subset_coset {n M : ℕ} [NeZero n] {w : ZMod n → ℝ}
    (hM : 0 < M) (hMn : M ∣ n)
    (hw0 : ∀ x, 0 ≤ w x) (_hwne : ∃ x, w x ≠ 0)
    (hsupp : ∀ j : ZMod n, dft n w j ≠ 0 → addOrderOf j ≤ M)
    (a : ZMod n)
    (hgap : ∀ i : ℕ, 0 < i → i < M → w (a + (i : ZMod n)) = 0) :
    ∀ x : ZMod n, w x ≠ 0 → M ∣ (x - a).val := by
  intro x hx
  obtain ⟨s, hs⟩ := hMn
  have hn : n = s * M := by rw [hs]; ring
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases Nat.lt_or_ge s 2 with hs2 | hs2
  · -- s = 1, so M = n: the gap covers every residue other than `a`.
    have hs1 : s = 1 := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; simp at hn; omega
      · omega
    subst hs1
    have hMn' : M = n := by omega
    set m := (x - a).val with hm
    by_contra hdiv
    have hm0 : m ≠ 0 := by
      intro h0; exact hdiv (by rw [h0]; exact dvd_zero M)
    have hmlt : m < M := by rw [hMn']; exact ZMod.val_lt _
    have hxa : a + ((m : ℕ) : ZMod n) = x := by
      rw [hm, ZMod.natCast_rightInverse (x - a)]; ring
    exact hx (by rw [← hxa]; exact hgap m (Nat.pos_of_ne_zero hm0) hmlt)
  · exact support_dvd_of_gap hn hs2 hM hw0 hsupp
      (fun i hi => hgap i (Finset.mem_Icc.1 hi).1 (by have := (Finset.mem_Icc.1 hi).2; omega)) hx

/-- Positive instance (non-vacuity, the `n = M` branch): the point mass at `0` on `ZMod 3`. -/
theorem support_example : ∀ x : ZMod 3, (fun y : ZMod 3 => if y = 0 then (1 : ℝ) else 0) x ≠ 0 → 3 ∣ (x - 0).val :=
  support_subset_coset (M := 3) (by norm_num) (dvd_refl 3)
    (fun x => by show (0:ℝ) ≤ (if x = 0 then 1 else 0); split_ifs <;> norm_num)
    ⟨0, by simp⟩
    (fun j _ => by
      calc addOrderOf j ≤ Fintype.card (ZMod 3) := addOrderOf_le_card_univ
        _ = 3 := ZMod.card 3)
    0
    (fun i hi hi3 => by
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · simp
      · simp; decide)

/-- The gap hypothesis cannot be dropped: the constant weight on `ZMod 3` with `M = 3`
satisfies every other hypothesis, yet `1` lies in its support and `3 ∤ 1`. -/
theorem gap_hypothesis_needed :
    ¬ ∀ x : ZMod 3, (fun _ : ZMod 3 => (1 : ℝ)) x ≠ 0 → 3 ∣ (x - 0).val := by
  intro h
  have := h 1 (by norm_num)
  revert this; decide

#print axioms support_subset_coset
#print axioms support_example
#print axioms gap_hypothesis_needed

end Sharpness.Cyclic
