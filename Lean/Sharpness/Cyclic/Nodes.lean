/-
Sharpness.Cyclic.Nodes
======================

The test polynomial of `Sharpness.Cyclic.TestPoly` vanishes at every vertex of
the regular `s`-gon, i.e. at the angles `(2k+1)π/s`, `k : ℤ`.  This is the
remaining sign input for the equality case of the cyclic gap lemma: together
with strict negativity off the vertices it shows that a weight realizing a gap
of exactly `M` is supported on the vertices.

Proof: product-to-sum turns the `j`-th term into
`(sin (2π j (k+1)/s) - sin (2π j k /s))/2`, and each full sine sum
`∑_{j=1}^{s-1} sin (2π j k / s)` vanishes by the involution `j ↦ s - j`.

-/
import Sharpness.Cyclic.TestPoly

set_option autoImplicit false

namespace Sharpness.Cyclic

open Real Finset

/-- The full sine sum over the nonzero residues vanishes. -/
lemma sine_sum_eq_zero (s : ℕ) (k : ℤ) :
    ∑ j ∈ Finset.range (s - 1), Real.sin (2 * π * ((j : ℝ) + 1) * (k : ℝ) / s) = 0 := by
  rcases Nat.lt_or_ge s 2 with hs | hs
  · have hz : s - 1 = 0 := by omega
    rw [hz]; simp
  have hs0 : (s : ℝ) ≠ 0 := by
    have : 0 < s := by omega
    positivity
  set f : ℕ → ℝ := fun j => Real.sin (2 * π * ((j : ℝ) + 1) * (k : ℝ) / s) with hf
  have hrefl := Finset.sum_range_reflect f (s - 1)
  have hneg : ∀ j ∈ Finset.range (s - 1), f (s - 1 - 1 - j) = -f j := by
    intro j hj
    have hjlt : j < s - 1 := Finset.mem_range.1 hj
    have hcast : (((s - 1 - 1 - j : ℕ)) : ℝ) + 1 = (s : ℝ) - ((j : ℝ) + 1) := by
      have h1 : s - 1 - 1 - j = s - 2 - j := by omega
      have h2 : (s - 2 - j) + j + 2 = s := by omega
      have h3 : (((s - 2 - j : ℕ)) : ℝ) + (j : ℝ) + 2 = (s : ℝ) := by
        exact_mod_cast congrArg (fun t : ℕ => (t : ℝ)) h2
      rw [h1]; linarith
    have harg : 2 * π * ((((s - 1 - 1 - j : ℕ)) : ℝ) + 1) * (k : ℝ) / s
        = -(2 * π * ((j : ℝ) + 1) * (k : ℝ) / s) + (k : ℤ) * (2 * π) := by
      rw [hcast]; field_simp; ring
    rw [hf]
    simp only
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have : ∑ j ∈ Finset.range (s - 1), f j = -∑ j ∈ Finset.range (s - 1), f j := by
    calc ∑ j ∈ Finset.range (s - 1), f j
        = ∑ j ∈ Finset.range (s - 1), f (s - 1 - 1 - j) := hrefl.symm
      _ = ∑ j ∈ Finset.range (s - 1), -f j := Finset.sum_congr rfl hneg
      _ = -∑ j ∈ Finset.range (s - 1), f j := by rw [Finset.sum_neg_distrib]
  linarith

/-- **The test polynomial vanishes at the vertices of the regular `s`-gon.** -/
theorem testPoly_eq_zero_at_node (s : ℕ) (k : ℤ) :
    testPoly (π / s) (s - 1) ((2 * (k : ℝ) + 1) * π / s) = 0 := by
  rcases Nat.lt_or_ge s 2 with hs | hs
  · have hz : s - 1 = 0 := by omega
    rw [hz]; simp [testPoly]
  have hs0 : (s : ℝ) ≠ 0 := by
    have : 0 < s := by omega
    positivity
  have hterm : ∀ j ∈ Finset.range (s - 1),
      Real.sin (((j : ℕ) + 1 : ℕ) * (π / s)) * Real.cos (((j : ℕ) + 1 : ℕ) * ((2 * (k : ℝ) + 1) * π / s))
        = (1 / 2) * Real.sin (2 * π * ((j : ℝ) + 1) * ((k : ℤ) + 1 : ℤ) / s)
            - (1 / 2) * Real.sin (2 * π * ((j : ℝ) + 1) * (k : ℝ) / s) := by
    intro j _
    set A : ℝ := (((j : ℕ) + 1 : ℕ) : ℝ) * (π / s) with hA
    set B : ℝ := (((j : ℕ) + 1 : ℕ) : ℝ) * ((2 * (k : ℝ) + 1) * π / s) with hB
    have hp2s : Real.sin A * Real.cos B = (Real.sin (A + B) + Real.sin (A - B)) / 2 := by
      rw [Real.sin_add, Real.sin_sub]; ring
    have h1 : A + B = 2 * π * ((j : ℝ) + 1) * ((k : ℤ) + 1 : ℤ) / s := by
      rw [hA, hB]; push_cast; field_simp; ring
    have h2 : A - B = -(2 * π * ((j : ℝ) + 1) * (k : ℝ) / s) := by
      rw [hA, hB]; push_cast; field_simp; ring
    rw [hp2s, h1, h2, Real.sin_neg]; ring
  rw [testPoly, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sine_sum_eq_zero s ((k : ℤ) + 1), sine_sum_eq_zero s k]
  ring

#print axioms sine_sum_eq_zero
#print axioms testPoly_eq_zero_at_node

end Sharpness.Cyclic
