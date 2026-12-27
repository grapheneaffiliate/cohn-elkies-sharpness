import Sharpness.RealRates

/-!
# Losses in the Gaussian window comparison

No uniform lower bound on σ-1 is needed. The residual after relative
losses is a positive square divided by 8σ. Squaring the noisy bounds
retains strict gain and gives explicit error coefficients.
-/

set_option autoImplicit false
open Real

namespace Sharpness

noncomputable def allowance (σ : ℝ) := (σ - 1) / (8 * σ)
noncomputable def retained (σ : ℝ) := (σ + 1) / 2

theorem margin {σ : ℝ} (hσ : 1 < σ) :
    0 < allowance σ ∧ allowance σ < 1/8 ∧ 1 < retained σ ∧
    σ * (1 - 2 * allowance σ) - retained σ * (1 + 2 * allowance σ) =
      (σ - 1) ^ 2 / (8 * σ) := by
  have h : 0 < σ := zero_lt_one.trans hσ
  have h' : 0 < σ - 1 := sub_pos.mpr hσ
  unfold allowance retained
  refine ⟨by positivity, ?_, by linarith, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · field_simp
    ring

theorem safe_loss {σ C ε Y : ℝ} (hσ : 1 < σ) (he : ε ≤ allowance σ)
    (hc : C * ε ^ 2 ≤ allowance σ) (hy : C * (Y⁻¹) ^ 2 ≤ allowance σ) :
    retained σ * (1 + C * (ε ^ 2 + (Y⁻¹) ^ 2)) < σ * (1 - 2 * ε) := by
  obtain ⟨_, _, hp, h⟩ := margin hσ
  have hs := zero_lt_one.trans hσ
  have hp0 := zero_lt_one.trans hp
  have hpos := div_pos (sq_pos_of_pos (sub_pos.mpr hσ)) (show 0 < 8 * σ by positivity)
  linarith only [h, hpos, mul_le_mul_of_nonneg_left he hs.le,
    mul_le_mul_of_nonneg_left hc hp0.le, mul_le_mul_of_nonneg_left hy hp0.le]

theorem square_noisy {p A B E : ℝ} (hp : 1 < p) (hb : 0 ≤ B) (h : B ≤ A + E) :
    B ^ 2 ≤ p * A ^ 2 + p / (p - 1) * E ^ 2 := by
  have hp1 := sub_pos.mpr hp
  have he : p * A ^ 2 + p / (p - 1) * E ^ 2 - (A + E) ^ 2 =
      ((p - 1) * A - E) ^ 2 / (p - 1) := by field_simp; ring
  refine (pow_le_pow_left₀ hb h 2).trans ?_
  exact sub_nonneg.mp (he.symm ▸ div_nonneg (sq_nonneg _) hp1.le)

/-- Here Z = L/(2π)², D = (2π H)² and xⱼ = √Mⱼ.
The errors may already include powers of the window center Y. -/
theorem window_constants {σ ε Y D Z x₀ x₂ x₃ E₀ E₂ : ℝ}
    (hσ : 1 < σ) (he : ε ≤ allowance σ)
    (hy : 0 ≤ Y) (hd : 0 < D) (hz : 0 ≤ Z) (h₀ : 0 ≤ x₀) (h₂ : 0 ≤ x₂)
    (h3 : σ * (1 - 2 * ε) * Y * Z ≤ x₃)
    (hu : x₂ ≤ (1 + 2 * allowance σ) * Z + E₂)
    (hl : (1 - 2 * allowance σ) * Z ≤ x₂ + E₂)
    (h0 : Y ^ 2 * x₀ ≤ D * Z + E₀) :
    let p := retained σ
    let q := (1 - 2 * allowance σ) / D
    1 < p ∧ 0 < q ∧
    p * Y ^ 2 * x₂ ^ 2 ≤ x₃ ^ 2 + (p * Y * E₂) ^ 2 / (p - 1) ∧
    q ^ 2 / 2 * Y ^ 4 * x₀ ^ 2 ≤ x₂ ^ 2 + (E₂ + q * E₀) ^ 2 := by
  intro p q
  obtain ⟨_, ha, hp, h⟩ := margin hσ
  have hs := zero_lt_one.trans hσ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : 0 < q := div_pos (by linarith only [ha]) hd
  have hm : p * (1 + 2 * allowance σ) ≤ σ * (1 - 2 * ε) := by
    change retained σ * _ ≤ _
    linarith only [h, div_nonneg (sq_nonneg (σ - 1)) (show 0 ≤ 8 * σ by positivity),
      mul_le_mul_of_nonneg_left he hs.le]
  have hua : p * Y * x₂ ≤ x₃ + p * Y * E₂ := by
    linarith only [h3, mul_le_mul_of_nonneg_right hm (show 0 ≤ Y * Z by positivity),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ p * Y by positivity)]
  have hla : q * Y ^ 2 * x₀ ≤ x₂ + (E₂ + q * E₀) := by
    have heq : q * D = 1 - 2 * allowance σ := div_mul_cancel₀ _ hd.ne'
    linarith only [hl, mul_le_mul_of_nonneg_left h0 hq.le, congrArg (· * Z) heq]
  refine ⟨hp, hq, ?_, ?_⟩
  · have ht := square_noisy (show 1 < p from hp) (by positivity) hua
    apply le_of_mul_le_mul_left _ hp0
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  · have ht := square_noisy (by norm_num : (1:ℝ) < 2) (by positivity) hla
    norm_num at ht
    linarith only [ht]

theorem log_four : (4 : ℝ) / 3 < Real.log 4 := by
  have h := Real.lt_log_one_add_of_pos (show (0:ℝ) < 1 by norm_num)
  norm_num at h
  rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

end Sharpness

#print axioms Sharpness.margin
#print axioms Sharpness.safe_loss
#print axioms Sharpness.window_constants
#print axioms Sharpness.log_four
