/-
Sharpness.Cyclic.Quadrature
===========================

Discrete Fourier transform on `ZMod n`, the passage from the frequency-order
hypothesis to vanishing of the low modes, and the resulting quadrature identity
against the test polynomial of `Sharpness.Cyclic.TestPoly`.

-/
import Mathlib.Data.ZMod.Basic
import Sharpness.Cyclic.TestPoly

set_option autoImplicit false

namespace Sharpness.Cyclic

open Real Finset

/-- The angle attached to a residue: `ang n x = 2π x.val / n`. -/
noncomputable def ang (n : ℕ) (x : ZMod n) : ℝ := 2 * π * (x.val : ℝ) / n

/-- Unnormalized discrete Fourier transform of a real weight on `ZMod n`,
with the convention `ŵ(j) = ∑ₓ w x · e(−j x / n)`. -/
noncomputable def dft (n : ℕ) [NeZero n] (w : ZMod n → ℝ) (j : ZMod n) : ℂ :=
  ∑ x : ZMod n, (w x : ℂ) * Complex.exp ((-((j.val * x.val : ℕ) : ℝ) * (2 * π / n) : ℝ) * Complex.I)

lemma term_re (c θ : ℝ) :
    ((c : ℂ) * Complex.exp ((θ : ℝ) * Complex.I)).re = c * Real.cos θ := by
  simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma term_im (c θ : ℝ) :
    ((c : ℂ) * Complex.exp ((θ : ℝ) * Complex.I)).im = c * Real.sin θ := by
  simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Real part of the DFT (the cosine transform). -/
lemma dft_re (n : ℕ) [NeZero n] (w : ZMod n → ℝ) (j : ZMod n) :
    (dft n w j).re = ∑ x : ZMod n, w x * Real.cos ((j.val : ℝ) * ang n x) := by
  classical
  have key : ∀ x : ZMod n,
      (-((j.val * x.val : ℕ) : ℝ) * (2 * π / n)) = -((j.val : ℝ) * ang n x) := by
    intro x; simp only [ang]; push_cast; ring
  rw [dft, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [term_re, key x, Real.cos_neg]

/-- Imaginary part of the DFT (minus the sine transform). -/
lemma dft_im (n : ℕ) [NeZero n] (w : ZMod n → ℝ) (j : ZMod n) :
    (dft n w j).im = -∑ x : ZMod n, w x * Real.sin ((j.val : ℝ) * ang n x) := by
  classical
  have key : ∀ x : ZMod n,
      (-((j.val * x.val : ℕ) : ℝ) * (2 * π / n)) = -((j.val : ℝ) * ang n x) := by
    intro x; simp only [ang]; push_cast; ring
  have h1 : (dft n w j).im = ∑ x : ZMod n, -(w x * Real.sin ((j.val : ℝ) * ang n x)) := by
    rw [dft, Complex.im_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [term_im, key x, Real.sin_neg, mul_neg]
  rw [h1, Finset.sum_neg_distrib]

/-- If a mode vanishes, both its cosine and sine transforms vanish. -/
lemma cos_sin_sum_eq_zero {n : ℕ} [NeZero n] {w : ZMod n → ℝ} {j : ZMod n} (hj : dft n w j = 0) :
    (∑ x : ZMod n, w x * Real.cos ((j.val : ℝ) * ang n x)) = 0 ∧
      (∑ x : ZMod n, w x * Real.sin ((j.val : ℝ) * ang n x)) = 0 := by
  constructor
  · rw [← dft_re n w j, hj, Complex.zero_re]
  · have := dft_im n w j
    rw [hj, Complex.zero_im] at this
    linarith [this]

/-- A vanishing mode kills every shifted cosine sum at that frequency. -/
lemma cos_sum_shift_eq_zero {n : ℕ} [NeZero n] {w : ZMod n → ℝ} {j : ZMod n} (hj : dft n w j = 0) (c : ℝ) :
    ∑ x : ZMod n, w x * Real.cos ((j.val : ℝ) * ang n x + c) = 0 := by
  obtain ⟨hc, hs⟩ := cos_sin_sum_eq_zero hj
  have : ∀ x : ZMod n, w x * Real.cos ((j.val : ℝ) * ang n x + c)
      = Real.cos c * (w x * Real.cos ((j.val : ℝ) * ang n x))
        - Real.sin c * (w x * Real.sin ((j.val : ℝ) * ang n x)) := by
    intro x; rw [Real.cos_add]; ring
  rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hc, hs]
  ring

/-- **Frequency orders.** If `n = s * M` then every frequency `j` with
`1 ≤ j ≤ s - 1` has additive order `n / gcd n j > M` in `ZMod n`. -/
lemma M_lt_addOrderOf {n M s j : ℕ} [NeZero n] (hn : n = s * M) (hM : 1 ≤ M)
    (hj1 : 1 ≤ j) (hj2 : j ≤ s - 1) : M < addOrderOf ((j : ℕ) : ZMod n) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hj2; omega
    · exact h
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hj2' : j ≤ s' := by simpa using hj2
  rw [ZMod.addOrderOf_coe j hn0]
  by_contra hcon
  rw [not_lt] at hcon
  have hgn : Nat.gcd n j ∣ n := Nat.gcd_dvd_left n j
  have hgj : Nat.gcd n j ∣ j := Nat.gcd_dvd_right n j
  have hglej : Nat.gcd n j ≤ j := Nat.le_of_dvd (by omega) hgj
  have hchain : n < n := by
    calc n = n / Nat.gcd n j * Nat.gcd n j := (Nat.div_mul_cancel hgn).symm
      _ ≤ M * Nat.gcd n j := Nat.mul_le_mul hcon (le_refl _)
      _ ≤ M * s' := Nat.mul_le_mul (le_refl M) (le_trans hglej hj2')
      _ = s' * M := Nat.mul_comm _ _
      _ < s' * M + M := Nat.lt_add_of_pos_right hM
      _ = n := by rw [hn]; ring
  exact absurd hchain (lt_irrefl n)

/-- **Low modes vanish.** Under the frequency-order hypothesis, the modes
`1, …, s-1` of `w` all vanish. -/
lemma dft_low_modes_eq_zero {n M s : ℕ} [NeZero n] {w : ZMod n → ℝ} (hn : n = s * M) (hM : 1 ≤ M)
    (hsupp : ∀ j : ZMod n, dft n w j ≠ 0 → addOrderOf j ≤ M) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ s - 1) : dft n w ((j : ℕ) : ZMod n) = 0 := by
  by_contra h
  exact absurd (hsupp _ h) (not_le.2 (M_lt_addOrderOf hn hM hj1 hj2))

/-- **Quadrature.** The test polynomial of degree `s-1` has zero constant term,
so a weight whose modes `1, …, s-1` vanish integrates it to zero, around any
centre `θ₀`. -/
theorem testPoly_quadrature {n M s : ℕ} [NeZero n] {w : ZMod n → ℝ} (hn : n = s * M) (hM : 1 ≤ M)
    (hsupp : ∀ j : ZMod n, dft n w j ≠ 0 → addOrderOf j ≤ M) (θ₀ : ℝ) :
    ∑ x : ZMod n, w x * testPoly (π / s) (s - 1) (ang n x - θ₀) = 0 := by
  classical
  have expand : ∀ x : ZMod n, w x * testPoly (π / s) (s - 1) (ang n x - θ₀)
      = ∑ j ∈ Finset.range (s - 1),
          w x * (Real.sin (((j : ℕ) + 1 : ℕ) * (π / s))
            * Real.cos (((j : ℕ) + 1 : ℕ) * (ang n x - θ₀))) := by
    intro x; rw [testPoly, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => expand x, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjlt : j + 1 ≤ s - 1 := by
    have := Finset.mem_range.1 hj; omega
  have hjn : j + 1 < n := by
    have hs : s - 1 < n := by
      have : s ≤ s * M := Nat.le_mul_of_pos_right s hM
      have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      omega
    omega
  have hval : (((j + 1 : ℕ) : ZMod n)).val = j + 1 := ZMod.val_natCast_of_lt hjn
  have hzero := dft_low_modes_eq_zero hn hM hsupp (j := j + 1) (by omega) hjlt
  have hsum := cos_sum_shift_eq_zero hzero (-(((j : ℝ) + 1) * θ₀))
  rw [hval] at hsum
  have : ∀ x : ZMod n,
      w x * (Real.sin (((j : ℕ) + 1 : ℕ) * (π / s)) * Real.cos (((j : ℕ) + 1 : ℕ) * (ang n x - θ₀)))
        = Real.sin (((j : ℕ) + 1 : ℕ) * (π / s))
            * (w x * Real.cos (((j + 1 : ℕ) : ℝ) * ang n x + -(((j : ℝ) + 1) * θ₀))) := by
    intro x
    have harg : (((j : ℕ) + 1 : ℕ) : ℝ) * (ang n x - θ₀)
        = ((j + 1 : ℕ) : ℝ) * ang n x + -(((j : ℝ) + 1) * θ₀) := by push_cast; ring
    rw [harg]; ring
  rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.mul_sum, hsum, mul_zero]

#print axioms dft_re
#print axioms dft_im
#print axioms M_lt_addOrderOf
#print axioms dft_low_modes_eq_zero
#print axioms testPoly_quadrature

end Sharpness.Cyclic
