import Sharpness.JetCriterion

/-!
# The first modular identity on a finite coefficient interval

The coefficient tests for E₄ᵇ E₆ᶜ imply those for Δᵗ E₄ᵇ E₆ᶜ via
1728 Δ = E₄³ − E₆². Picking t at the final index makes every earlier
coefficient vanish and leaves a nonzero coefficient there. Removing
that index gives the induction step, for arbitrary complex data.
-/

set_option autoImplicit false

namespace Sharpness.JetRank

noncomputable def modularCoeff (b c i : ℕ) : ℂ := ((mono 0 b c i).1 : ℂ)

private theorem shifted_first (k l : ℕ) (X : Vector)
    (h : ∀ b c : ℕ, 4*b+6*c=k → (∑ i ∈ Finset.range l, modularCoeff b c i * X i) = 0) :
    ∀ t b c : ℕ, 12*t+4*b+6*c=k →
      (∑ i ∈ Finset.range l, column disc t [⟨1,0,b,c⟩] (2*i) * X i) = 0 := by
  intro t
  induction t with
  | zero =>
    intro b c hw
    have hc (i : ℕ) : column disc 0 [⟨1,0,b,c⟩] (2*i) = modularCoeff b c i := by
      simp [modularCoeff, mono, column, read, lift, show 2*i/2 = i by omega]
    simp only [hc]
    exact h b c (by omega)
  | succ t ih =>
    intro b c hw
    suffices he : (1728 : ℂ) *
        (∑ i ∈ Finset.range l, column disc (t+1) [⟨1,0,b,c⟩] (2*i) * X i) = 0 from
      (mul_eq_zero.mp he).resolve_left (by norm_num)
    rw [Finset.mul_sum]
    simp only [← mul_assoc, column_relation, sub_mul, Finset.sum_sub_distrib]
    rw [ih (b+3) c (by omega), ih b (c+2) (by omega), sub_self]

theorem first_identity (k l : ℕ) (hk : k%4=0) (hl : l ≤ k/12+1) (X : Vector)
    (h : ∀ b c : ℕ, 4*b+6*c=k → (∑ i ∈ Finset.range l, modularCoeff b c i * X i) = 0) :
    ∀ i < l, X i = 0 := by
  induction l with
  | zero => intro i hi; omega
  | succ l ih =>
    let b := (k - 12*l)/4
    have hx := shifted_first k (l+1) X h l b 0 (by unfold b; omega)
    have h0 : Leading 0 false (combine [⟨1,0,b,0⟩]) := by
      simp [Leading, combine, term_constant]
    have hp : Leading (2*l/2) (decide (2*l%2 ≠ 0)) (lift disc l (combine [⟨1,0,b,0⟩])) := by
      simpa [show 2*l/2 = l by omega] using leading_lift disc l h0
    obtain ⟨hb, hn⟩ := leading_column (2*l) hp
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at hx
    · have hz := (mul_eq_zero.mp hx).resolve_left hn
      have hi := ih (by omega) (by
        intro a c hw
        have he := h a c hw
        rwa [Finset.sum_range_succ, hz, mul_zero, add_zero] at he)
      intro i hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | rfl
      · exact hi i hlt
      · exact hz
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      exact mul_eq_zero_of_left (hb (2*i) (by omega)) _

/-- All monomials in weight k+2 have constant coefficient one.
Their differences are cusp forms, so vanishing on these differences
gives a unique choice of the free constant P₀ for the full test. -/
theorem adjust_zero (k l : ℕ) (hk : 0 < k) (hm : k % 4 = 0) (P : Vector)
    (h : ∀ b c a d : ℕ, 4*b+6*c=k+2 → 4*a+6*d=k+2 →
      (∑ i ∈ Finset.range (l+1), (modularCoeff b c i - modularCoeff a d i) * P i) = 0) :
    ∃! z : ℂ, ∀ b c : ℕ, 4*b+6*c=k+2 →
        (∑ i ∈ Finset.range (l+1), modularCoeff b c i * Function.update P 0 z i) = 0 := by
  let R := fun b c : ℕ => ∑ i ∈ Finset.range (l+1), modularCoeff b c i * P i
  have ev (z : ℂ) (b c : ℕ) :
      (∑ i ∈ Finset.range (l+1), modularCoeff b c i * Function.update P 0 z i) =
          R b c - P 0 + z := by
    have h0 : modularCoeff b c 0 = 1 := by
      simp [modularCoeff, mono, combine, term_constant]
    simp only [R, Finset.sum_range_succ', Function.update_self, Function.update_of_ne
      (Nat.succ_ne_zero _), h0, one_mul, add_sub_cancel_right]
  let a := (k-4)/4
  have ha : 4*a+6*1=k+2 := by unfold a; omega
  refine ⟨P 0 - R a 1, ?_, ?_⟩
  · intro b c hw
    have he := h b c a 1 hw ha
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at he
    change R b c = R a 1 at he
    rw [ev, he]
    ring
  · intro z hz
    specialize hz a 1 ha
    rw [ev] at hz
    linear_combination hz

/-- The first identity fails with just one extra coefficient at k = 4.
The only monomial is E₄, whose initial coefficients are 1 and 240. -/
theorem first_boundary :
    ∃ X : Vector, (∀ b c : ℕ, 4*b+6*c=4 →
      (∑ i ∈ Finset.range 2, modularCoeff b c i * X i) = 0) ∧ X 1 ≠ 0 := by
  let X : Vector := fun n => if n = 0 then -240 else 1
  refine ⟨X, ?_, ?_⟩
  · intro b c hw
    obtain ⟨rfl, rfl⟩ : b = 1 ∧ c = 0 := by omega
    have q0 : (mono 0 1 0 0).1 = 1 := by decide +kernel
    have q1 : (mono 0 1 0 1).1 = 240 := by decide +kernel
    norm_num [Finset.sum_range_succ, modularCoeff, q0, q1, X]
  · norm_num [X]

#print axioms first_identity
#print axioms adjust_zero
#print axioms first_boundary

end Sharpness.JetRank
