import Sharpness.JetCriterion

/-!
# Ramanujan's product rule through a prescribed order

The operator 12 q d/dq acts coefficientwise. The identities on the
generators are needed only through the order at which the product
is tested. No cancellation of a modular form or division in the
coefficient ring is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Sharpness.JetRank
open PowerSeries

noncomputable def mon (a b c : ℕ) : ZSeries :=
  (PowerSeries.mk e2)^a * ((PowerSeries.mk e4)^b * (PowerSeries.mk e6)^c)

def TruncD (l : ℕ) (f g : ZSeries) : Prop :=
  ∀ n ≤ l, 12 * (n : ℤ) * coeff n f = coeff n g

theorem TruncD.mul {l : ℕ} {f g u v : ZSeries} (hf : TruncD l f u) (hg : TruncD l g v) :
    TruncD l (f * g) (u * g + f * v) := by
  intro n hn
  rw [map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hi
  have hij : i + j = n := Finset.mem_antidiagonal.mp hi
  change 12 * (n : ℤ) * (coeff i f * coeff j g) =
    coeff i u * coeff j g + coeff i f * coeff j v
  rw [← hf i (by omega), ← hg j (by omega), ← hij, Nat.cast_add]
  ring

theorem TruncD.pow {l : ℕ} {f u : ZSeries} (hf : TruncD l f u) (a : ℕ) :
    TruncD l (f^a) ((a : ZSeries) * f^(a-1) * u) := by
  induction a with
  | zero =>
    intro n _
    rw [pow_zero, coeff_one]
    cases n <;> simp
  | succ a ih =>
    have eq : (a : ZSeries) * f^(a-1) * u * f + f^a * u =
        ((a+1 : ℕ) : ZSeries) * f^(a+1-1) * u := by
      cases a with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
        ring
    rw [pow_succ, ← eq]
    exact ih.mul hf

theorem TruncD.gen {l : ℕ} {f g u : ZSeries} (m : ℕ)
    (hf : TruncD l f ((m : ZSeries) * (g * f - u))) (a : ℕ) :
    TruncD l (f^a) ((m : ZSeries) * a * (g * f^a - f^(a-1) * u)) := by
  have eq : (a : ZSeries) * f^(a-1) * ((m : ZSeries) * (g * f - u)) =
      (m : ZSeries) * a * (g * f^a - f^(a-1) * u) := by
    cases a with
    | zero => simp
    | succ i =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring
  rw [← eq]
  exact hf.pow a

theorem ram_product (l : ℕ)
    (h2 : ∀ n ≤ l, 12*(n:ℤ)*e2 n = mul e2 e2 n - e4 n)
    (h4 : ∀ n ≤ l, 3*(n:ℤ)*e4 n = mul e2 e4 n - e6 n)
    (h6 : ∀ n ≤ l, 2*(n:ℤ)*e6 n = mul e2 e6 n - mul e4 e4 n)
    (a b c n : ℕ) (hn : n ≤ l) :
    12*(n:ℤ)*coeff n (mon a b c) =
      ((a:ℤ)+4*b+6*c)*coeff n (mon (a+1) b c)
      - (a:ℤ)*coeff n (mon (a-1) (b+1) c)
      - 4*(b:ℤ)*coeff n (mon a (b-1) (c+1))
      - 6*(c:ℤ)*coeff n (mon a (b+2) (c-1)) := by
  let x := PowerSeries.mk e2
  let y := PowerSeries.mk e4
  let z := PowerSeries.mk e6
  have hx : TruncD l x (1 * (x * x - y)) := by
    intro i hi
    simp only [x, y, one_mul, map_sub, ← series_mul, coeff_mk]
    exact h2 i hi
  have hy : TruncD l y (4 * (x * y - z)) := by
    intro i hi
    simp only [x, y, z, coeff_num 4, map_sub, ← series_mul, coeff_mk]
    linear_combination 4 * h4 i hi
  have hz : TruncD l z (6 * (x * z - y * y)) := by
    intro i hi
    simp only [x, y, z, coeff_num 6, map_sub, ← series_mul, coeff_mk]
    linear_combination 6 * h6 i hi
  have der := (TruncD.gen 1 hx a).mul ((TruncD.gen 4 hy b).mul (TruncD.gen 6 hz c))
  have final : TruncD l (mon a b c)
      (((a : ZSeries) + 4*b + 6*c) * mon (a+1) b c
        - a * mon (a-1) (b+1) c
        - 4 * b * mon a (b-1) (c+1)
        - 6 * c * mon a (b+2) (c-1)) := by
    convert der using 1
    · rfl
    simp only [mon, x, y, z, Nat.cast_one, Nat.cast_ofNat, pow_add, pow_one]
    ring
  have h := final n hn
  rw [h]
  simp only [map_sub, add_mul, map_add, mul_assoc, coeff_natCast_mul, coeff_num 4, coeff_num 6]

#print axioms TruncD.mul
#print axioms TruncD.pow
#print axioms TruncD.gen
#print axioms ram_product

end Sharpness.JetRank
