import Sharpness.Motif

/-!
# The finite autocorrelation and power spectrum

The forward formula expands the squared absolute value. Its inverse
uses orthogonality of the actual coordinate pairing from Motif.
-/

set_option autoImplicit false

namespace Sharpness.Motif

open Finset
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]

theorem conjugate (χ : AddChar (ZMod n) ℂ) (v : ZMod n) :
    conj (χ (-v)) = χ v := by
  have hp : χ (-v) ^ n = 1 := by
    rw [← χ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, χ.map_zero_eq_one]
  have h1 : Complex.normSq (χ (-v)) = 1 := by
    apply (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one (NeZero.ne n)).mp
    rw [← map_pow, hp, map_one, one_pow]
  have hn : χ (-v) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  apply mul_left_cancel₀ hn
  rw [Complex.mul_conj, h1, Complex.ofReal_one, ← χ.map_add_eq_mul, neg_add_cancel,
    χ.map_zero_eq_one]

noncomputable def mark (S : Finset (H n d)) (x : H n d) : ℝ :=
  if x ∈ S then 1 else 0

noncomputable def correlation (S : Finset (H n d)) (v : H n d) : ℝ :=
  ∑ t : H n d, mark S t * mark S (t-v)

noncomputable def amplitude (χ : AddChar (ZMod n) ℂ) (S : Finset (H n d)) (u : H n d) : ℂ :=
  ∑ t : H n d, χ (-(pair t u)) * (mark S t : ℂ)

noncomputable def spectrum (χ : AddChar (ZMod n) ℂ) (S : Finset (H n d)) (u : H n d) : ℝ :=
  Complex.normSq (amplitude χ S u)

theorem correlation_count (S : Finset (H n d)) (v : H n d) :
    correlation S v = ((S.filter fun x => x-v ∈ S).card : ℝ) := by
  simp [correlation, mark, ← Finset.sum_filter]
  congr 1
  ext t
  simp [and_comm]

theorem amplitude_sum (χ : AddChar (ZMod n) ℂ) (S : Finset (H n d)) (u : H n d) :
    amplitude χ S u = ∑ t ∈ S, χ (-(pair t u)) := by
  unfold amplitude
  have he (t : H n d) : χ (-pair t u) * (mark S t : ℂ) =
      if t ∈ S then χ (-pair t u) else 0 := by
    by_cases ht : t ∈ S <;> simp [mark, ht]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp

theorem spectrum_square (χ : AddChar (ZMod n) ℂ) (S : Finset (H n d)) (u : H n d) :
    spectrum χ S u = ‖∑ t ∈ S, χ (-(pair t u))‖^2 := by
  rw [spectrum, amplitude_sum, Complex.normSq_eq_norm_sq]

theorem correlation_nonneg (S : Finset (H n d)) (v : H n d) : 0 ≤ correlation S v := by
  rw [correlation_count]
  exact Nat.cast_nonneg _

theorem spectrum_nonneg (χ : AddChar (ZMod n) ℂ) (S : Finset (H n d)) (u : H n d) :
    0 ≤ spectrum χ S u := Complex.normSq_nonneg _

theorem origins (χ : AddChar (ZMod n) ℂ) (S : Finset (H n d)) :
    correlation S 0 = (S.card : ℝ) ∧ spectrum χ S 0 = (S.card : ℝ)^2 := by
  constructor
  · simp [correlation_count]
  · simp [spectrum_square, pair_zero_right]

theorem forward (χ : AddChar (ZMod n) ℂ) (S : Finset (H n d)) (u : H n d) :
    (spectrum χ S u : ℂ) =
      ∑ v : H n d, χ (-(pair v u)) * (correlation S v : ℂ) := by
  rw [spectrum, ← Complex.mul_conj]
  simp only [amplitude, map_sum, map_mul, conjugate, Complex.conj_ofReal,
    correlation, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Fintype.sum_equiv (Equiv.subLeft t) _ _ fun r => ?_
  change χ (-pair t u) * (mark S t : ℂ) * (χ (pair r u) * (mark S r : ℂ)) =
    χ (-pair (t-r) u) * ((mark S t : ℂ) * (mark S (t-(t-r)) : ℂ))
  rw [sub_sub_cancel, pair_sub_left, neg_sub, sub_eq_add_neg, χ.map_add_eq_mul]
  ring

theorem inverse (χ : AddChar (ZMod n) ℂ) (hi : Function.Injective χ)
    (S : Finset (H n d)) (v : H n d) :
    (correlation S v : ℂ) = (Fintype.card (H n d) : ℂ)⁻¹ *
      ∑ u : H n d, χ (pair v u) * (spectrum χ S u : ℂ) := by
  have ht (x u : H n d) :
      χ (pair v u) * (χ (-pair x u) * (correlation S x : ℂ)) =
        χ (pair (v-x) u) * (correlation S x : ℂ) := by
    rw [pair_sub_left, sub_eq_add_neg, χ.map_add_eq_mul, mul_assoc]
  have hone : (Fintype.card (H n d) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  have hinner : (∑ u : H n d, χ (pair v u) * (spectrum χ S u : ℂ)) =
      (Fintype.card (H n d) : ℂ) * (correlation S v : ℂ) := by
    simp_rw [forward, Finset.mul_sum, ht]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, orthogonality χ hi]
    simp [sub_eq_zero, ite_mul]
  rw [hinner, inv_mul_cancel_left₀ hone]

#print axioms conjugate
#print axioms correlation_count
#print axioms amplitude_sum
#print axioms spectrum_square
#print axioms correlation_nonneg
#print axioms spectrum_nonneg
#print axioms origins
#print axioms forward
#print axioms inverse

end Sharpness.Motif
