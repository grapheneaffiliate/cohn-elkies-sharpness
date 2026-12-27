/-
Sharpness.Cyclic.Rigidity
=========================

Support rigidity in the equality case of the cyclic gap lemma: a nonnegative
weight whose Fourier support has order at most `M` and whose support has a gap
of exactly `M` is supported on a single coset of `M ℤ/n ℤ`.

-/
import Sharpness.Cyclic.Gap
import Sharpness.Cyclic.Nodes

set_option autoImplicit false

namespace Sharpness.Cyclic

open Real Finset

/-- The test polynomial is `2π`-periodic. -/
lemma testPoly_sub_int_mul_two_pi (φ α : ℝ) (N : ℕ) (q : ℤ) :
    testPoly φ N (α - (q : ℝ) * (2 * π)) = testPoly φ N α := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : (((j : ℕ) + 1 : ℕ) : ℝ) * (α - (q : ℝ) * (2 * π))
      = (((j : ℕ) + 1 : ℕ) : ℝ) * α - (((j + 1 : ℕ) * q : ℤ) : ℝ) * (2 * π) := by
    push_cast; ring
  rw [harg, Real.cos_sub_int_mul_two_pi]

/-- General arc estimate. -/
lemma cos_lt_cos_pi_div_of_abs {n M s : ℕ} (hn : n = s * M) (hs : 2 ≤ s) (hM : 1 ≤ M)
    {t : ℝ} (h1 : (M : ℝ) + 1 ≤ |t|) (h2 : |t| ≤ 2 * (n : ℝ) - ((M : ℝ) + 1)) :
    Real.cos (π * t / n) < Real.cos (π / s) := by
  have hnpos : 0 < n := by rw [hn]; exact Nat.mul_pos (by omega) hM
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hs
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnr : (n : ℝ) = (s : ℝ) * M := by exact_mod_cast hn
  have hAeq : π / s = π * (M : ℝ) / n := by rw [hnr]; field_simp
  have hMn : (M : ℝ) + 1 ≤ n := by
    have h2s : (2 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith
  have hB_le_pi : π * ((M : ℝ) + 1) / n ≤ π := by
    rw [div_le_iff₀ hn0]
    have := mul_le_mul_of_nonneg_left hMn (le_of_lt Real.pi_pos)
    linarith
  have hA_nonneg : (0 : ℝ) ≤ π * (M : ℝ) / n := by positivity
  have hBnn : (0 : ℝ) ≤ π * ((M : ℝ) + 1) / n := by positivity
  have hstep : Real.cos (π * ((M : ℝ) + 1) / n) < Real.cos (π * (M : ℝ) / n) := by
    refine Real.cos_lt_cos_of_nonneg_of_le_pi hA_nonneg hB_le_pi ?_
    have hnum : π * (M : ℝ) < π * ((M : ℝ) + 1) := by nlinarith [Real.pi_pos]
    gcongr
  rw [hAeq]
  refine lt_of_le_of_lt ?_ hstep
  have habs : Real.cos (π * t / n) = Real.cos (π * |t| / n) := by
    rcases abs_cases t with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]
    · rw [he]
      rw [show π * -t / n = -(π * t / n) by ring, Real.cos_neg]
  rw [habs]
  rcases le_total (|t|) (n : ℝ) with hle | hgt
  · refine Real.cos_le_cos_of_nonneg_of_le_pi hBnn ?_ ?_
    · rw [div_le_iff₀ hn0]; nlinarith [Real.pi_pos]
    · gcongr
  · have hrefl : π * |t| / n = 2 * π - π * (2 * (n : ℝ) - |t|) / n := by
      field_simp; ring
    rw [hrefl, Real.cos_two_pi_sub]
    refine Real.cos_le_cos_of_nonneg_of_le_pi hBnn ?_ ?_
    · rw [div_le_iff₀ hn0]; nlinarith [Real.pi_pos]
    · gcongr
      linarith

/-- Parity/divisibility: off the multiples of `M` the `s`-fold angle avoids `π`. -/
lemma cos_s_mul_ne_neg_one_of_not_dvd {n M s m : ℕ} (hn : n = s * M) (hM : 1 ≤ M) (hs : 1 ≤ s)
    (hnd : ¬ (M ∣ m)) :
    Real.cos ((s : ℝ) * (π * (2 * (m : ℝ) - (M : ℝ)) / n)) ≠ -1 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hnr : (n : ℝ) = (s : ℝ) * M := by exact_mod_cast hn
  have hre : (s : ℝ) * (π * (2 * (m : ℝ) - (M : ℝ)) / n)
      = π * (2 * (m : ℝ) - (M : ℝ)) / M := by rw [hnr]; field_simp
  rw [hre]
  intro hcon
  rw [Real.cos_eq_neg_one_iff] at hcon
  obtain ⟨k, hk⟩ := hcon
  have hM' : (M : ℝ) ≠ 0 := ne_of_gt hM0
  have hkey : 2 * (m : ℝ) = 2 * ((M : ℝ) * ((k : ℝ) + 1)) := by
    field_simp at hk
    nlinarith [hk, Real.pi_pos]
  have hint : ((2 * (m : ℤ) : ℤ) : ℝ) = ((2 * ((M : ℤ) * (k + 1)) : ℤ) : ℝ) := by
    push_cast; linarith [hkey]
  have h2 : (2 * (m : ℤ) : ℤ) = 2 * ((M : ℤ) * (k + 1)) := by exact_mod_cast hint
  have h3 : (m : ℤ) = (M : ℤ) * (k + 1) := by omega
  exact hnd (Int.natCast_dvd_natCast.1 ⟨k + 1, h3⟩)

/-- At a multiple of `M` the test polynomial vanishes (vertex of the `s`-gon). -/
lemma testPoly_eq_zero_of_dvd {n M s m : ℕ} (hn : n = s * M) (hM : 1 ≤ M) (hs : 2 ≤ s)
    (hd : M ∣ m) :
    testPoly (π / s) (s - 1) (π * (2 * (m : ℝ) - (M : ℝ)) / n) = 0 := by
  obtain ⟨q, rfl⟩ := hd
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hs0 : (0 : ℝ) < s := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hs
  have hnr : (n : ℝ) = (s : ℝ) * M := by exact_mod_cast hn
  have harg : π * (2 * ((M * q : ℕ) : ℝ) - (M : ℝ)) / n
      = (2 * (((q : ℤ) - 1 : ℤ) : ℝ) + 1) * π / s := by
    rw [hnr]; push_cast; field_simp; ring
  rw [harg]
  exact testPoly_eq_zero_at_node s ((q : ℤ) - 1)

/-- **Support rigidity.** If the support of `w` has a gap of exactly `M` starting at `a`,
every support point lies in the coset `a + M ℤ/n ℤ`. -/
theorem support_dvd_of_gap {n M s : ℕ} [NeZero n] {w : ZMod n → ℝ} (hn : n = s * M)
    (hs : 2 ≤ s) (hM : 1 ≤ M)
    (hw0 : ∀ x, 0 ≤ w x)
    (hsupp : ∀ j : ZMod n, dft n w j ≠ 0 → addOrderOf j ≤ M)
    {a : ZMod n} (hgap : ∀ i ∈ Finset.Icc 1 (M - 1), w (a + (i : ZMod n)) = 0)
    {x : ZMod n} (hx : w x ≠ 0) : M ∣ (x - a).val := by
  classical
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    exact_mod_cast this
  set θ₀ : ℝ := ang n a + π * (M : ℝ) / n with hθ₀
  -- the value of the test polynomial at a point of `ZMod n`
  have hval : ∀ y : ZMod n, w y ≠ 0 →
      (testPoly (π / s) (s - 1) (ang n y - θ₀) = 0 ∧ M ∣ (y - a).val)
        ∨ testPoly (π / s) (s - 1) (ang n y - θ₀) < 0 := by
    intro y hy
    set m := (y - a).val with hmdef
    have hm : m < n := ZMod.val_lt _
    have hya : a + ((m : ℕ) : ZMod n) = y := by
      rw [hmdef, ZMod.natCast_rightInverse (y - a)]; ring
    have hm2 : ¬ (1 ≤ m ∧ m ≤ M - 1) := by
      rintro ⟨h1, h2⟩
      exact hy (by rw [← hya]; exact hgap m (Finset.mem_Icc.2 ⟨h1, h2⟩))
    obtain ⟨q, hq⟩ := ang_add_natCast a m hm
    have hβ : ang n a + 2 * π * (m : ℝ) / n - (q : ℝ) * (2 * π) - θ₀
        = π * (2 * (m : ℝ) - (M : ℝ)) / n - ((q : ℤ) : ℝ) * (2 * π) := by
      rw [hθ₀]; push_cast; field_simp; ring
    have hrw : testPoly (π / s) (s - 1) (ang n y - θ₀)
        = testPoly (π / s) (s - 1) (π * (2 * (m : ℝ) - (M : ℝ)) / n) := by
      rw [← hya, hq, hβ, testPoly_sub_int_mul_two_pi]
    by_cases hd : M ∣ m
    · exact Or.inl ⟨by rw [hrw]; exact testPoly_eq_zero_of_dvd hn hM hs hd, hd⟩
    · refine Or.inr ?_
      rw [hrw]
      have hmge : M + 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · exact absurd (h0 ▸ dvd_zero M) hd
        · rcases Nat.lt_or_ge m M with h | h
          · omega
          · rcases eq_or_lt_of_le h with h' | h'
            · exact absurd (h' ▸ dvd_refl M) hd
            · omega
      have habs : |2 * (m : ℝ) - (M : ℝ)| = 2 * (m : ℝ) - (M : ℝ) := by
        have : (M : ℝ) + 1 ≤ m := by exact_mod_cast hmge
        rw [abs_of_nonneg]; linarith
      refine testPoly_neg_of_cos_lt hs ?_ ?_
      · refine cos_lt_cos_pi_div_of_abs hn hs hM ?_ ?_
        · rw [habs]
          have : (M : ℝ) + 1 ≤ m := by exact_mod_cast hmge
          linarith
        · rw [habs]
          have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
          linarith
      · exact cos_s_mul_ne_neg_one_of_not_dvd hn hM (by omega) hd
  by_contra hcon
  have hquad : ∑ y : ZMod n, w y * testPoly (π / s) (s - 1) (ang n y - θ₀) = 0 :=
    testPoly_quadrature hn hM hsupp θ₀
  have hle : ∀ y ∈ (Finset.univ : Finset (ZMod n)),
      w y * testPoly (π / s) (s - 1) (ang n y - θ₀) ≤ 0 := by
    intro y _
    rcases eq_or_lt_of_le (hw0 y) with h0 | hpos
    · rw [← h0]; simp
    · rcases hval y (ne_of_gt hpos) with ⟨hz, _⟩ | hneg
      · rw [hz, mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (hw0 y) (le_of_lt hneg)
  have hlt : ∃ y ∈ (Finset.univ : Finset (ZMod n)),
      w y * testPoly (π / s) (s - 1) (ang n y - θ₀) < 0 := by
    refine ⟨x, Finset.mem_univ _, ?_⟩
    have hpos : 0 < w x := lt_of_le_of_ne (hw0 x) (Ne.symm hx)
    rcases hval x hx with ⟨_, hd⟩ | hneg
    · exact absurd hd hcon
    · exact mul_neg_of_pos_of_neg hpos hneg
  have hsum : ∑ y : ZMod n, w y * testPoly (π / s) (s - 1) (ang n y - θ₀)
      < ∑ _y : ZMod n, (0 : ℝ) := Finset.sum_lt_sum hle hlt
  rw [Finset.sum_const_zero, hquad] at hsum
  exact absurd hsum (lt_irrefl 0)

#print axioms testPoly_sub_int_mul_two_pi
#print axioms cos_lt_cos_pi_div_of_abs
#print axioms cos_s_mul_ne_neg_one_of_not_dvd
#print axioms testPoly_eq_zero_of_dvd
#print axioms support_dvd_of_gap

end Sharpness.Cyclic
