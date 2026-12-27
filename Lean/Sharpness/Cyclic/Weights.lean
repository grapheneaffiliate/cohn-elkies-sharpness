import Sharpness.Cyclic.Quadrature
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Ring.GeomSum

/-!
# Equality on a cyclic coset

For n = sM the low s Fourier coefficients, including the constant
coefficient, recover the mass at every point of a fixed M-coset.
Use any injective complex additive character.
-/

set_option autoImplicit false

namespace Sharpness.Cyclic

open Finset

variable {n M s : ℕ} [NeZero n]

omit [NeZero n] in
theorem point_filter (χ : AddChar (ZMod n) ℂ) (hi : Function.Injective χ)
    (x : ZMod n) (hx : (s : ZMod n) * x = 0) :
    (∑ j ∈ range s, χ ((j : ZMod n) * x)) = if x = 0 then (s:ℂ) else 0 := by
  by_cases he : x = 0
  · simp [he]
  rw [ite_eq_right he]
  have hne : χ x - 1 ≠ 0 := sub_ne_zero.mpr (fun e => he (hi (e.trans χ.map_zero_eq_one.symm)))
  have hs : χ x ^ s = 1 := by
    rw [← χ.map_nsmul_eq_pow, nsmul_eq_mul, hx, χ.map_zero_eq_one]
  have hp (j : ℕ) : χ ((j : ZMod n) * x) = χ x ^ j := by
    rw [← χ.map_nsmul_eq_pow, nsmul_eq_mul]
  simp_rw [hp]
  exact (mul_eq_zero.mp ((geom_sum_mul (χ x) s).trans (sub_eq_zero.mpr hs))).resolve_right hne

theorem coset_killed (hn : n = s * M) {a x : ZMod n} (h : M ∣ (x-a).val) :
    (s : ZMod n) * (x-a) = 0 := by
  obtain ⟨d, hd⟩ := h
  calc
    (s : ZMod n) * (x-a) = ((s * (x-a).val : ℕ) : ZMod n) := by
      rw [Nat.cast_mul, ZMod.natCast_rightInverse]
    _ = ((n * d : ℕ) : ZMod n) := by rw [hd, ← Nat.mul_assoc, ← hn]
    _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem recover_coset (χ : AddChar (ZMod n) ℂ) (hi : Function.Injective χ)
    (hn : n = s * M) (hs : 0 < s) {a : ZMod n} {w : ZMod n → ℝ}
    (hc : ∀ y, w y ≠ 0 → M ∣ (y-a).val)
    (hz : ∀ j : ℕ, 0 < j → j < s →
      ∑ y : ZMod n, χ (-(y * (j : ZMod n))) * (w y : ℂ) = 0)
    (x : ZMod n) (hx : M ∣ (x-a).val) :
    (s : ℂ) * (w x : ℂ) = ∑ y : ZMod n, (w y : ℂ) := by
  have hxy (y : ZMod n) : (∑ j ∈ range s, χ ((j : ZMod n) * (x-y))) * (w y : ℂ) =
      if x = y then (s:ℂ) * (w y : ℂ) else 0 := by
    by_cases hy : w y = 0
    · simp [hy]
    have hk : (s : ZMod n) * (x-y) = 0 := by
      rw [show x-y = (x-a) - (y-a) by ring, mul_sub, coset_killed hn hx,
          coset_killed hn (hc y hy), sub_self]
    simp only [point_filter χ hi _ hk, sub_eq_zero, ite_mul, zero_mul]
  have hterm (j : ℕ) (y : ZMod n) :
      χ ((j : ZMod n) * (x-y)) * (w y : ℂ) =
        χ ((j : ZMod n) * x) * (χ (-(y * (j : ZMod n))) * (w y : ℂ)) := by
    rw [mul_sub, mul_comm (j : ZMod n) y, sub_eq_add_neg, χ.map_add_eq_mul, mul_assoc]
  have he : (∑ y : ZMod n, (∑ j ∈ range s, χ ((j : ZMod n) * (x-y))) * (w y : ℂ))
      = (s : ℂ) * (w x : ℂ) := by simp_rw [hxy]; simp
  rw [← he]
  simp_rw [Finset.sum_mul, hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hs)]
  · simp
  · intro j hj hne
    rw [hz j (Nat.pos_of_ne_zero hne) (mem_range.mp hj), mul_zero]

theorem constant_on_coset (χ : AddChar (ZMod n) ℂ) (hi : Function.Injective χ)
    (hM : 0 < M) (hMn : M ∣ n) {a : ZMod n} {w : ZMod n → ℝ}
    (hw : ∀ y, 0 ≤ w y) (hne : ∃ y, w y ≠ 0)
    (hc : ∀ y, w y ≠ 0 → M ∣ (y-a).val)
    (ho : ∀ k : ZMod n, (∑ y : ZMod n, χ (-(y*k)) * (w y : ℂ)) ≠ 0 → addOrderOf k ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ZMod n, w x = if M ∣ (x-a).val then c else 0 := by
  obtain ⟨s, he⟩ := hMn
  have hn : n = s * M := he.trans (Nat.mul_comm M s)
  have hs : 0 < s := Nat.pos_of_ne_zero fun hz => NeZero.ne n (by rw [hn, hz, zero_mul])
  have hz : ∀ j : ℕ, 0 < j → j < s →
      ∑ y : ZMod n, χ (-(y * (j : ZMod n))) * (w y : ℂ) = 0 := by
    intro j hj hj'
    by_contra hh
    exact (M_lt_addOrderOf hn hM hj (by omega)).not_ge (ho _ hh)
  obtain ⟨b,hb⟩ := hne
  have hf := recover_coset χ hi hn hs hc hz
  refine ⟨w b, lt_of_le_of_ne (hw b) (Ne.symm hb), ?_⟩
  intro x
  split
  · rename_i hx
    have hne' : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    apply Complex.ofReal_injective
    exact mul_left_cancel₀ hne' ((hf x hx).trans (hf b (hc b hb)).symm)
  · rename_i hx
    exact Classical.byContradiction fun h => hx (hc x h)

#print axioms constant_on_coset
#print axioms point_filter
#print axioms coset_killed
#print axioms recover_coset

end Sharpness.Cyclic
