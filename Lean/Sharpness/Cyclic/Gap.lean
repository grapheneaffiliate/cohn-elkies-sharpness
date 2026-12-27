/-
Sharpness.Cyclic.Gap
====================

The cyclic gap bound: if `w ≥ 0` is nonzero on `ZMod n`, `M ∣ n`, and every
frequency in the Fourier support of `w` has additive order at most `M`, then the
support of `w` meets every window `{a+1, …, a+M}` of `M` consecutive residues,
i.e. the longest cyclic gap of the support is at most `M`.

-/
import Sharpness.Cyclic.Quadrature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

set_option autoImplicit false

namespace Sharpness.Cyclic

open Real Finset

/-- Arc estimate: a residue outside the open window of angular length `2π/s`
centred at the middle of the gap has `cos α < cos (π/s)`. -/
lemma cos_beta_lt_cos_pi_div {n M s m : ℕ} (hn : n = s * M) (hs : 2 ≤ s) (hM : 1 ≤ M)
    (hm : m < n) (hm2 : ¬ (1 ≤ m ∧ m ≤ M)) :
    Real.cos (π * (2 * (m : ℝ) - (M : ℝ) - 1) / n) < Real.cos (π / s) := by
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
    exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hs
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hnr : (n : ℝ) = (s : ℝ) * M := by exact_mod_cast hn
  -- `π / s = π * M / n`
  have hAeq : π / s = π * (M : ℝ) / n := by
    rw [hnr]; field_simp
  -- `M + 1 ≤ n`
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMn : (M : ℝ) + 1 ≤ n := by
    have h2M : 2 * (M : ℝ) ≤ n := by
      rw [hnr]
      have h2s : (2 : ℝ) ≤ s := by exact_mod_cast hs
      nlinarith
    linarith
  have hB_le_pi : π * ((M : ℝ) + 1) / n ≤ π := by
    rw [div_le_iff₀ hn0]
    have := mul_le_mul_of_nonneg_left hMn (le_of_lt Real.pi_pos)
    linarith
  have hA_nonneg : (0 : ℝ) ≤ π * (M : ℝ) / n := by positivity
  -- `cos (π (M+1)/n) < cos (π M / n)`
  have hstep : Real.cos (π * ((M : ℝ) + 1) / n) < Real.cos (π * (M : ℝ) / n) := by
    refine Real.cos_lt_cos_of_nonneg_of_le_pi hA_nonneg hB_le_pi ?_
    have hnum : π * (M : ℝ) < π * ((M : ℝ) + 1) := by nlinarith [Real.pi_pos]
    gcongr
  have hmr : (m : ℝ) < n := by exact_mod_cast hm
  rw [hAeq]
  refine lt_of_le_of_lt ?_ hstep
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · -- `m = 0`: the angle is exactly `-π(M+1)/n`
    have : π * (2 * ((0 : ℕ) : ℝ) - (M : ℝ) - 1) / n = -(π * ((M : ℝ) + 1) / n) := by
      push_cast; ring
    rw [this, Real.cos_neg]
  · -- `M + 1 ≤ m ≤ n - 1`
    have hmM : (M : ℝ) + 1 ≤ m := by
      have : M + 1 ≤ m := by omega
      exact_mod_cast this
    set t : ℝ := 2 * (m : ℝ) - (M : ℝ) - 1 with ht
    have ht_lo : (M : ℝ) + 1 ≤ t := by rw [ht]; nlinarith
    have ht_hi : t ≤ 2 * (n : ℝ) - (M : ℝ) - 3 := by
      have : (m : ℝ) ≤ (n : ℝ) - 1 := by
        have : m + 1 ≤ n := by omega
        have : ((m : ℝ)) + 1 ≤ n := by exact_mod_cast this
        linarith
      rw [ht]; linarith
    have hBnn : (0 : ℝ) ≤ π * ((M : ℝ) + 1) / n := by positivity
    rcases le_total t (n : ℝ) with hle | hgt
    · -- angle in `[π(M+1)/n, π]`
      refine Real.cos_le_cos_of_nonneg_of_le_pi hBnn ?_ ?_
      · rw [div_le_iff₀ hn0]; nlinarith [Real.pi_pos]
      · gcongr
    · -- angle in `(π, 2π - π(M+1)/n]`: reflect
      have hrefl : π * t / n = 2 * π - π * (2 * (n : ℝ) - t) / n := by
        field_simp; ring
      rw [hrefl, Real.cos_two_pi_sub]
      refine Real.cos_le_cos_of_nonneg_of_le_pi hBnn ?_ ?_
      · rw [div_le_iff₀ hn0]; nlinarith [Real.pi_pos]
      · gcongr
        nlinarith [Real.pi_pos]

/-- Parity: the `s`-fold angle never hits `π` mod `2π`, because the gap centre
sits at a half-integer index. -/
lemma cos_s_mul_beta_ne_neg_one {n M s m : ℕ} (hn : n = s * M) (hM : 1 ≤ M) (hs : 1 ≤ s) :
    Real.cos ((s : ℝ) * (π * (2 * (m : ℝ) - (M : ℝ) - 1) / n)) ≠ -1 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hnr : (n : ℝ) = (s : ℝ) * M := by exact_mod_cast hn
  have hre : (s : ℝ) * (π * (2 * (m : ℝ) - (M : ℝ) - 1) / n)
      = π * (2 * (m : ℝ) - (M : ℝ) - 1) / M := by
    rw [hnr]; field_simp
  rw [hre]
  intro hcon
  rw [Real.cos_eq_neg_one_iff] at hcon
  obtain ⟨k, hk⟩ := hcon
  have hpi : π ≠ 0 := Real.pi_ne_zero
  -- `π (1 + 2k) = π (2m - M - 1)/M`  ⟹  `2m = 2(M + kM) + 1`
  have hM' : (M : ℝ) ≠ 0 := ne_of_gt hM0
  have hkey : 2 * (m : ℝ) = 2 * ((M : ℝ) + (k : ℝ) * M) + 1 := by
    field_simp at hk
    nlinarith [hk, Real.pi_pos]
  have hint : ((2 * (m : ℤ) : ℤ) : ℝ) = (((2 * ((M : ℤ) + k * M) + 1 : ℤ)) : ℝ) := by
    push_cast
    linarith [hkey]
  have : (2 * (m : ℤ) : ℤ) = 2 * ((M : ℤ) + k * M) + 1 := by exact_mod_cast hint
  omega

/-- Translation bookkeeping: the angle of `a + m` differs from
`ang a + 2π m/n` by an integer multiple of `2π`. -/
lemma ang_add_natCast {n : ℕ} [NeZero n] (a : ZMod n) (m : ℕ) (hm : m < n) :
    ∃ q : ℕ, ang n (a + (m : ZMod n)) = ang n a + 2 * π * (m : ℝ) / n - (q : ℝ) * (2 * π) := by
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    exact_mod_cast this
  refine ⟨(a.val + m) / n, ?_⟩
  have hval : (a + (m : ZMod n)).val = (a.val + m) % n := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt hm]
  have hdm : n * ((a.val + m) / n) + (a.val + m) % n = a.val + m := Nat.div_add_mod _ _
  have hdmr : (n : ℝ) * (((a.val + m) / n : ℕ) : ℝ) + ((((a.val + m) % n : ℕ)) : ℝ)
      = (a.val : ℝ) + (m : ℝ) := by exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) hdm
  simp only [ang, hval]
  field_simp
  nlinarith [hdmr]

/-- **Strict negativity of the test polynomial at every support point.** -/
lemma testPoly_neg_at_support {n M s : ℕ} [NeZero n] {w : ZMod n → ℝ} (hn : n = s * M)
    (hs : 2 ≤ s) (hM : 1 ≤ M) {a : ZMod n}
    (hgap : ∀ i ∈ Finset.Icc 1 M, w (a + (i : ZMod n)) = 0)
    {x : ZMod n} (hx : w x ≠ 0) :
    testPoly (π / s) (s - 1) (ang n x - (ang n a + π * ((M : ℝ) + 1) / n)) < 0 := by
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    exact_mod_cast this
  set m := (x - a).val with hmdef
  have hm : m < n := ZMod.val_lt _
  have hxa : a + ((m : ℕ) : ZMod n) = x := by
    rw [hmdef, ZMod.natCast_rightInverse (x - a)]; ring
  have hm2 : ¬ (1 ≤ m ∧ m ≤ M) := by
    rintro ⟨h1, h2⟩
    exact hx (by rw [← hxa]; exact hgap m (Finset.mem_Icc.2 ⟨h1, h2⟩))
  obtain ⟨q, hq⟩ := ang_add_natCast a m hm
  rw [← hxa, hq]
  have hβ : ang n a + 2 * π * (m : ℝ) / n - (q : ℝ) * (2 * π)
        - (ang n a + π * ((M : ℝ) + 1) / n)
      = π * (2 * (m : ℝ) - (M : ℝ) - 1) / n - ((q : ℤ) : ℝ) * (2 * π) := by
    push_cast; field_simp; ring
  rw [hβ]
  set β : ℝ := π * (2 * (m : ℝ) - (M : ℝ) - 1) / n with hβdef
  refine testPoly_neg_of_cos_lt hs ?_ ?_
  · rw [Real.cos_sub_int_mul_two_pi]
    exact cos_beta_lt_cos_pi_div hn hs hM hm hm2
  · have hrw : (s : ℝ) * (β - ((q : ℤ) : ℝ) * (2 * π))
        = (s : ℝ) * β - ((s * q : ℤ) : ℝ) * (2 * π) := by push_cast; ring
    rw [hrw, Real.cos_sub_int_mul_two_pi]
    exact cos_s_mul_beta_ne_neg_one hn hM (by omega)

/-- **Cyclic gap bound.** If `w ≥ 0` is nonzero on `ZMod n`, `M ∣ n`, `0 < M`, and every
frequency in the Fourier support of `w` has additive order at most `M`, then every
window of `M` consecutive residues meets the support of `w`. -/
theorem exists_support_in_window {n M : ℕ} [NeZero n] {w : ZMod n → ℝ}
    (hM : 0 < M) (hMn : M ∣ n)
    (hw0 : ∀ x, 0 ≤ w x) (hwne : ∃ x, w x ≠ 0)
    (hsupp : ∀ j : ZMod n, dft n w j ≠ 0 → addOrderOf j ≤ M)
    (a : ZMod n) : ∃ i ∈ Finset.Icc 1 M, w (a + (i : ZMod n)) ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := hMn
  have hn : n = c * M := by rw [hc]; ring
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · simp at hn; omega
    · exact h
  obtain ⟨x₀, hx₀⟩ := hwne
  rcases eq_or_lt_of_le hc1 with hc1' | hc2
  · -- `c = 1`, i.e. `M = n`: the window is everything
    have hMn' : M = n := by rw [hn, ← hc1', one_mul]
    by_cases h : (x₀ - a).val = 0
    · refine ⟨M, Finset.mem_Icc.2 ⟨hM, le_refl M⟩, ?_⟩
      have h2 := ZMod.natCast_rightInverse (x₀ - a)
      rw [h] at h2
      have h3 : (0 : ZMod n) = x₀ - a := by simpa using h2
      have hx0a : x₀ = a := sub_eq_zero.1 h3.symm
      have hz : ((M : ℕ) : ZMod n) = 0 := by rw [hMn']; exact ZMod.natCast_self n
      rw [hz, add_zero, ← hx0a]; exact hx₀
    · refine ⟨(x₀ - a).val, Finset.mem_Icc.2 ?_, ?_⟩
      · have hlt : (x₀ - a).val < n := ZMod.val_lt _
        omega
      · have hxa : a + (((x₀ - a).val : ℕ) : ZMod n) = x₀ := by
          rw [ZMod.natCast_rightInverse (x₀ - a)]; ring
        rw [hxa]; exact hx₀
  · -- `c ≥ 2`: the arc argument
    by_contra hcon
    have hgap : ∀ i ∈ Finset.Icc 1 M, w (a + (i : ZMod n)) = 0 := by
      intro i hi
      by_contra hne
      exact hcon ⟨i, hi, hne⟩
    set θ₀ : ℝ := ang n a + π * ((M : ℝ) + 1) / n with hθ₀
    have hquad : ∑ x : ZMod n, w x * testPoly (π / c) (c - 1) (ang n x - θ₀) = 0 :=
      testPoly_quadrature hn hM hsupp θ₀
    have hle : ∀ x ∈ (Finset.univ : Finset (ZMod n)),
        w x * testPoly (π / c) (c - 1) (ang n x - θ₀) ≤ 0 := by
      intro x _
      rcases eq_or_lt_of_le (hw0 x) with h0 | hpos
      · rw [← h0]; simp
      · have hx : w x ≠ 0 := ne_of_gt hpos
        have := testPoly_neg_at_support hn hc2 hM hgap hx
        exact mul_nonpos_of_nonneg_of_nonpos (hw0 x) (le_of_lt this)
    have hlt : ∃ x ∈ (Finset.univ : Finset (ZMod n)),
        w x * testPoly (π / c) (c - 1) (ang n x - θ₀) < 0 := by
      refine ⟨x₀, Finset.mem_univ _, ?_⟩
      have hpos : 0 < w x₀ := lt_of_le_of_ne (hw0 x₀) (Ne.symm hx₀)
      have := testPoly_neg_at_support hn hc2 hM hgap hx₀
      exact mul_neg_of_pos_of_neg hpos this
    have : ∑ x : ZMod n, w x * testPoly (π / c) (c - 1) (ang n x - θ₀)
        < ∑ _x : ZMod n, (0 : ℝ) := Finset.sum_lt_sum hle hlt
    rw [Finset.sum_const_zero, hquad] at this
    exact absurd this (lt_irrefl 0)

#print axioms cos_beta_lt_cos_pi_div
#print axioms cos_s_mul_beta_ne_neg_one
#print axioms ang_add_natCast
#print axioms testPoly_neg_at_support
#print axioms exists_support_in_window

end Sharpness.Cyclic
