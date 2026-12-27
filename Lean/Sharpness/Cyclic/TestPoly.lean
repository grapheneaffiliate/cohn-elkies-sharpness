/-
Sharpness.Cyclic.TestPoly
=========================

The explicit extremal test trigonometric polynomial used in the cyclic
frequency-order / gap lemma.

For a parameter `φ` and degree bound `N` put

  `P_{φ,N}(α) = ∑_{j=1}^{N} sin (j φ) * cos (j α)`.

The key closed identity (proved by induction on `N`, using only the
product-to-sum formulas) is

  `2 (cos α - cos φ) * P_{φ,N}(α)
      = sin φ + sin (N φ) * cos ((N+1) α) - sin ((N+1) φ) * cos (N α)`.

Specializing `φ = π / s`, `N = s - 1` collapses the right-hand side to
`sin (π/s) * (1 + cos (s α))`, which is `2 sin (π/s) cos (s α / 2) ^ 2 ≥ 0`.
Hence `P` is `≤ 0` wherever `cos α < cos (π/s)` (i.e. outside the open arc
of length `2π/s` around `0`), and strictly negative unless `cos (s α / 2) = 0`
(i.e. away from the vertices of the regular `s`-gon).

`P` has no constant term, so it has mean zero on the circle; that is what makes
it usable against a measure whose Fourier modes `1, …, s-1` vanish.

-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

namespace Sharpness.Cyclic

open Real Finset

/-- `testPoly φ N α = ∑_{j=1}^{N} sin (j φ) cos (j α)`, a cosine polynomial of
degree at most `N` with zero constant term. -/
noncomputable def testPoly (φ : ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, Real.sin ((j + 1 : ℕ) * φ) * Real.cos ((j + 1 : ℕ) * α)

@[simp] lemma testPoly_zero (φ α : ℝ) : testPoly φ 0 α = 0 := by
  simp [testPoly]

lemma testPoly_succ (φ : ℝ) (N : ℕ) (α : ℝ) :
    testPoly φ (N + 1) α
      = testPoly φ N α + Real.sin ((N + 1 : ℕ) * φ) * Real.cos ((N + 1 : ℕ) * α) := by
  simp [testPoly, Finset.sum_range_succ]

/-- **Closed form for the test polynomial.** Pure trigonometric identity,
valid for every `φ, α` and every degree `N`. -/
theorem two_mul_cos_sub_cos_mul_testPoly (φ α : ℝ) (N : ℕ) :
    2 * (Real.cos α - Real.cos φ) * testPoly φ N α
      = Real.sin φ + Real.sin (N * φ) * Real.cos ((N + 1 : ℕ) * α)
          - Real.sin ((N + 1 : ℕ) * φ) * Real.cos (N * α) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hA : ((N : ℝ) + 1 + 1) * α = ((N : ℝ) + 1) * α + α := by ring
      have hB : ((N : ℝ) + 1) * α = (N : ℝ) * α + α := by ring
      have hC : ((N : ℝ) + 1 + 1) * φ = ((N : ℝ) + 1) * φ + φ := by ring
      have hD : ((N : ℝ) + 1) * φ = (N : ℝ) * φ + φ := by ring
      rw [testPoly_succ]
      push_cast at ih ⊢
      rw [hA, hC, hB, hD]
      rw [hB, hD] at ih
      simp only [Real.cos_add, Real.sin_add] at ih ⊢
      linear_combination ih
        + (Real.cos ((N : ℝ) * α) *
            (Real.cos ((N : ℝ) * φ) * Real.sin φ + Real.cos φ * Real.sin ((N : ℝ) * φ)))
            * Real.sin_sq_add_cos_sq α
        - (Real.sin ((N : ℝ) * φ) *
            (Real.cos ((N : ℝ) * α) * Real.cos α - Real.sin ((N : ℝ) * α) * Real.sin α))
            * Real.sin_sq_add_cos_sq φ

/-- The regular-`s`-gon specialization: with `φ = π / s` and degree `N = s - 1`,
`2 (cos α - cos (π/s)) * P(α) = sin (π/s) * (1 + cos (s α))`. -/
theorem two_mul_cos_sub_cos_mul_testPoly_eq (s : ℕ) (hs : 1 ≤ s) (α : ℝ) :
    2 * (Real.cos α - Real.cos (π / s)) * testPoly (π / s) (s - 1) α
      = Real.sin (π / s) * (1 + Real.cos ((s : ℝ) * α)) := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcast : (((s - 1 : ℕ)) : ℝ) = (s : ℝ) - 1 := by
    have : (1 : ℕ) ≤ s := hs
    push_cast [Nat.cast_sub this]; ring
  have key := two_mul_cos_sub_cos_mul_testPoly (π / s) α (s - 1)
  have hn : s - 1 + 1 = s := Nat.sub_add_cancel hs
  rw [hn, hcast] at key
  have h2 : ((s : ℝ) - 1) * (π / s) = π - π / s := by
    field_simp
  have h3 : (s : ℝ) * (π / s) = π := by field_simp
  rw [h2, h3, Real.sin_pi_sub, Real.sin_pi] at key
  rw [key]; ring

/-- `0 < sin (π / s)` for `s ≥ 2`. -/
lemma sin_pi_div_pos {s : ℕ} (hs : 2 ≤ s) : 0 < Real.sin (π / s) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hs
  have h1 : (1 : ℝ) < s := by exact_mod_cast hs
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc π / s < π / 1 := by
        apply div_lt_div_of_pos_left Real.pi_pos (by norm_num) h1
    _ = π := by norm_num

/-- **Sign of the test polynomial.** Off the closed arc of angular length
`2π/s` around `0`, the test polynomial is nonpositive. -/
theorem testPoly_nonpos_of_cos_le {s : ℕ} (hs : 2 ≤ s) {α : ℝ}
    (h : Real.cos α < Real.cos (π / s)) :
    testPoly (π / s) (s - 1) α ≤ 0 := by
  have key := two_mul_cos_sub_cos_mul_testPoly_eq s (by omega) α
  have hsin := sin_pi_div_pos hs
  have hco : 0 ≤ 1 + Real.cos ((s : ℝ) * α) := by
    have := Real.neg_one_le_cos ((s : ℝ) * α); linarith
  have hRHS : 0 ≤ Real.sin (π / s) * (1 + Real.cos ((s : ℝ) * α)) := by positivity
  nlinarith [key, hRHS, sub_neg.2 h]

/-- **Strict sign of the test polynomial** away from the `s`-gon vertices. -/
theorem testPoly_neg_of_cos_lt {s : ℕ} (hs : 2 ≤ s) {α : ℝ}
    (h : Real.cos α < Real.cos (π / s)) (h2 : Real.cos ((s : ℝ) * α) ≠ -1) :
    testPoly (π / s) (s - 1) α < 0 := by
  have key := two_mul_cos_sub_cos_mul_testPoly_eq s (by omega) α
  have hsin := sin_pi_div_pos hs
  have hco : 0 < 1 + Real.cos ((s : ℝ) * α) := by
    have := Real.neg_one_le_cos ((s : ℝ) * α)
    rcases lt_or_eq_of_le this with h' | h'
    · linarith
    · exact absurd h'.symm h2
  have hRHS : 0 < Real.sin (π / s) * (1 + Real.cos ((s : ℝ) * α)) := by positivity
  nlinarith [key, hRHS, sub_neg.2 h]

#print axioms two_mul_cos_sub_cos_mul_testPoly
#print axioms two_mul_cos_sub_cos_mul_testPoly_eq
#print axioms testPoly_nonpos_of_cos_le
#print axioms testPoly_neg_of_cos_lt

end Sharpness.Cyclic
