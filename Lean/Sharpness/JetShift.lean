import Sharpness.JetRows

/-!
# Leading terms in arbitrary weight

The series multiplying both components has first term q. The higher
coefficients at indices 2, 3, ... are unrestricted integers. Repeated
multiplication therefore covers every power of the discriminant.
-/

set_option autoImplicit false

namespace Sharpness.JetRank

def shift (δ : Series) (f : Row) : Row
  | 0 => 0
  | j+1 => f j + ∑ b ∈ Finset.range j,
      (δ (j+1-b) * (f b).1, δ (j+1-b) * (f b).2)

def lift (δ : Series) : ℕ → Row → Row
  | 0, f => f
  | n+1, f => shift δ (lift δ n f)

theorem shift_at (δ : Series) (f : Row) (j : ℕ) (h : ∀ b < j, f b = 0) :
    shift δ f (j+1) = f j := by
  rw [shift, Finset.sum_eq_zero, add_zero]
  intro b hb
  rw [h b (Finset.mem_range.mp hb)]
  simp

theorem leading_shift {i : ℕ} {der : Bool} {f : Row} (δ : Series)
    (h : Leading i der f) : Leading (i+1) der (shift δ f) := by
  have before (b : ℕ) (hb : b < i) : f b = 0 := h.1 ⟨b, hb⟩
  constructor
  · rintro ⟨_|j, hj⟩
    · rfl
    · change shift δ f (j+1) = 0
      rw [shift_at δ f j (fun b hb => before b (by omega))]
      exact before j (by omega)
  · rw [shift_at δ f i before]
    exact h.2

theorem leading_lift {i : ℕ} {der : Bool} {f : Row} (δ : Series) (t : ℕ)
    (h : Leading i der f) : Leading (i+t) der (lift δ t f) := by
  induction t with
  | zero => exact h
  | succ t ih => exact leading_shift δ ih

theorem mul_constant (f g : Series) : mul f g 0 = f 0 * g 0 := by
  simp [mul]

theorem pow_constant (f : Series) (h : f 0 = 1) (j : ℕ) : pow f j 0 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow, mul_constant, h, ih, one_mul]

theorem term_constant (u : Term) : term u 0 = (u.z, u.z * u.a) := by
  have h2 : e2 0 = 1 := rfl
  have h4 : e4 0 = 1 := rfl
  have h6 : e6 0 = 1 := rfl
  simp [term, mul_constant, pow_constant e2 h2, pow_constant e4 h4, pow_constant e6 h6]

def Pivot (δ : Series) (k i : ℕ) (der : Bool) : Prop :=
  ∃ n p, Valid k n p ∧ Leading i der (lift δ n (combine p))

theorem low_pivots (δ : Series) (k i : ℕ) (h : WeightReduction.rowWeights k i)
    (hle : 12*i ≤ k) : Pivot δ k i false ∧ Pivot δ k i true := by
  obtain ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩⟩ := h
  constructor
  · refine ⟨i, [⟨1,0,c,d⟩], ?_, ?_⟩
    · simp [Valid]
      omega
    · have h0 : Leading 0 false (combine [⟨1,0,c,d⟩]) := by
        simp [Leading, combine, term_constant]
      simpa using leading_lift δ i h0
  · refine ⟨i, [⟨-1,0,c,d⟩, ⟨1,1,a,b⟩], ?_, ?_⟩
    · simp [Valid]
      omega
    · have h0 : Leading 0 true (combine [⟨-1,0,c,d⟩, ⟨1,1,a,b⟩]) := by
        simp [Leading, combine, term_constant]
      simpa using leading_lift δ i h0

theorem high_pivot (δ : Series) (k k₀ t i : ℕ) (hk : k = k₀ + 12*t)
    {der : Bool} {p : List Term} (hp : Certified k₀ i der p) :
    Pivot δ k (i+t) der := by
  refine ⟨t, p, ?_, leading_lift δ t hp.2⟩
  intro u hu
  obtain ⟨ha, hw⟩ := hp.1 u hu
  exact ⟨ha, by omega⟩

def Full (δ : Series) (k l : ℕ) : Prop :=
  (∀ i ≤ l, Pivot δ k i false) ∧ (∀ i < l, Pivot δ k i true)

theorem from_table (δ : Series) (k k₀ t l : ℕ) (hk : k = k₀ + 12*t)
    (hlow : ∀ n < t, WeightReduction.rowWeights k n)
    {v d : List (List Term)} (T : Table k₀ l v d) : Full δ k (l+t) := by
  constructor
  · intro i hi
    by_cases ht : i < t
    · exact (low_pivots δ k i (hlow i ht) (by omega)).1
    · have cert := T.1 ⟨i-t, by omega⟩
      have h := high_pivot δ k k₀ t (i-t) hk cert
      rwa [Nat.sub_add_cancel (by omega : t ≤ i)] at h
  · intro i hi
    by_cases ht : i < t
    · exact (low_pivots δ k i (hlow i ht) (by omega)).2
    · have cert := T.2 ⟨i-t, by omega⟩
      have h := high_pivot δ k k₀ t (i-t) hk cert
      rwa [Nat.sub_add_cancel (by omega : t ≤ i)] at h

theorem full_except (δ : Series) (k : ℕ) (hk : 0 < k) (hm : k%4 = 0)
    (h4 : k ≠ 4) (h12 : k ≠ 12) : Full δ k (k/12+1) := by
  rcases WeightReduction.allWeights k hk hm with h | h | ⟨k₀, t, hb, he, hs, hlow⟩
  · contradiction
  · contradiction
  rw [hs]
  obtain ⟨v, d, T⟩ := has_table k₀ hb
  exact from_table δ k k₀ t (k₀/12+1) he hlow T

theorem full_rootful (δ : Series) : Full δ 12 1 :=
  from_table δ 12 12 0 1 rfl (by intro n hn; omega) table12short

theorem full_witness (δ : Series) : Full δ 36 4 :=
  full_except δ 36 (by decide) (by decide) (by decide) (by decide)

#print axioms from_table
#print axioms full_except
#print axioms full_rootful
#print axioms full_witness
#print axioms shift_at
#print axioms leading_shift
#print axioms leading_lift
#print axioms mul_constant
#print axioms pow_constant
#print axioms term_constant
#print axioms low_pivots
#print axioms high_pivot

end Sharpness.JetRank
