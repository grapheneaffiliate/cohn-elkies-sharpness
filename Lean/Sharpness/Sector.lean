import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Angular inequalities and the paired zero-density bound

The input is the sector inequality for every angle in (0, π).
The two angles selected for the proof can be obtuse. All signs,
squaring steps, and the passage to a strict gap product are explicit.
-/

set_option autoImplicit false
open Real

namespace Sharpness

/-- If the support function is bounded on the open upper semicircle
and the vertical coefficient is positive, the maximizing angle is interior. -/
theorem upper_semicircle {u v r : ℝ} (hv : 0 < v)
    (h : ∀ θ : ℝ, 0 < θ → θ < π → u * cos θ + v * sin θ ≤ r) :
    u ^ 2 + v ^ 2 ≤ r ^ 2 := by
  let t := Real.sqrt (u ^ 2 + v ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hu : |u| < t := by
    apply lt_of_not_ge
    intro h₁
    have h₂ := pow_le_pow_left₀ ht.le h₁ 2
    rw [sq_abs, ht2] at h₂
    linarith [sq_pos_of_pos hv]
  have hlow : -1 < u / t := (lt_div_iff₀ ht).mpr (by linarith [(abs_lt.mp hu).1])
  have hhigh : u / t < 1 := (div_lt_iff₀ ht).mpr (by linarith [(abs_lt.mp hu).2])
  let θ := arccos (u / t)
  have hθ : 0 < θ := arccos_pos.mpr hhigh
  have hπ : θ < π := arccos_lt_pi.mpr hlow
  have hcos : cos θ = u / t := cos_arccos hlow.le hhigh.le
  have hsin : sin θ = v / t := by
    have heq : sin θ ^ 2 = (v / t) ^ 2 := by
      have hsq := sin_sq_add_cos_sq θ
      rw [hcos] at hsq
      calc
        sin θ ^ 2 = 1 - (u / t) ^ 2 := by linarith only [hsq]
        _ = (v / t) ^ 2 := by field_simp; linarith only [ht2]
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ hπ
    exact (sq_eq_sq₀ hs.le (by positivity)).mp heq
  have htr : t ≤ r := by
    have he := h θ hθ hπ
    rw [hcos, hsin] at he
    calc
      t = u * (u / t) + v * (v / t) := by field_simp; linarith only [ht2]
      _ ≤ r := he
  exact ht2 ▸ pow_le_pow_left₀ ht.le htr 2

/-- κ is the decay rate of one squared-radius profile, ρ the other
rate, and δ a lower uniform density of positive zeros with multiplicity. -/
def Indicator (κ ρ δ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < π →
    π * δ * sin θ ≤ κ * cos θ + π^2 * (1 - cos θ) / (2 * ρ)

theorem one_density {κ ρ δ : ℝ} (hl : 0 < ρ) (hd : 0 < δ) (H : Indicator κ ρ δ) :
    δ ^ 2 ≤ (κ / ρ) * (1 - κ * ρ / π ^ 2) := by
  have hp := Real.pi_pos
  let r := π ^ 2 / (2 * ρ)
  have h : (r - κ) ^ 2 + (π * δ) ^ 2 ≤ r ^ 2 := by
    apply upper_semicircle (by positivity)
    intro θ hθ hπ
    have he := H θ hθ hπ
    rw [show π ^ 2 * (1 - cos θ) / (2 * ρ) = r * (1 - cos θ) by
      dsimp [r]; ring] at he
    linarith only [he]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  calc
    π ^ 2 * δ ^ 2 ≤ r ^ 2 - (r - κ) ^ 2 := by linarith only [h]
    _ = π ^ 2 * (κ / ρ * (1 - κ * ρ / π ^ 2)) := by dsimp [r]; field_simp; ring

/-- Quantitative tradeoff with the two positivity hypotheses explicit. -/
theorem paired_density {κ ρ α β : ℝ} (hk : 0 < κ) (hl : 0 < ρ)
    (ha : 0 < α) (hb : 0 < β) (F : Indicator κ ρ α) (J : Indicator ρ κ β) :
    κ * ρ / π ^ 2 + α * β ≤ 1 := by
  let q := 1 - κ * ρ / π ^ 2
  have h₁ : α ^ 2 ≤ κ / ρ * q := one_density hl ha F
  have h₂ : β ^ 2 ≤ ρ / κ * q := by
    dsimp [q]
    simpa only [mul_comm ρ κ] using one_density hk hb J
  have hq : 0 < q := pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos ha) h₁)
    (div_pos hk hl).le
  have hsq : (α * β) ^ 2 ≤ q ^ 2 := by
    calc
      (α * β) ^ 2 = α ^ 2 * β ^ 2 := by ring
      _ ≤ (κ / ρ * q) * (ρ / κ * q) :=
        mul_le_mul h₁ h₂ (sq_nonneg _) ((sq_nonneg _).trans h₁)
      _ = q ^ 2 := by field_simp
  have hh : α * β ≤ q := (sq_le_sq₀ (by positivity) hq.le).mp hsq
  dsimp [q] at hh
  linarith only [hh]

/-- Specialization to clamped meshes of maximal gaps A and B. -/
theorem clamped_gap {κ ρ A B : ℝ} (hk : 0 < κ) (hl : 0 < ρ)
    (ha : 0 < A) (hb : 0 < B) (F : Indicator κ ρ (2 / A)) (J : Indicator ρ κ (2 / B)) :
    4 < A * B := by
  have hp := Real.pi_pos
  have h := paired_density hk hl (by positivity) (by positivity) F J
  have he : 4 / (A * B) < 1 := by
    rw [show 4 / (A * B) = 2 / A * (2 / B) by field_simp; ring]
    linarith only [h, show 0 < κ * ρ / π ^ 2 by positivity]
  simpa only [one_mul] using (div_lt_iff₀ (mul_pos ha hb)).mp he


/-- The rates of exp(−4π |x|² / 5) cos(3π |x|² / 5) saturate the bound.
The proof below checks the angular data, including the obtuse half. -/
theorem sector_witness :
    Indicator (4 * π / 5) (4 * π / 5) (3 / 5) ∧
    (4 * π / 5) * (4 * π / 5) / π ^ 2 + (3 : ℝ) / 5 * (3 / 5) = 1 := by
  have hp := Real.pi_pos
  constructor
  · intro θ _ _
    have hsq : (-7 * cos θ + 24 * sin θ)^2 ≤ (25:ℝ)^2 := by
      linarith only [sin_sq_add_cos_sq θ, sq_nonneg (24 * cos θ + 7 * sin θ)]
    have h : -7 * cos θ + 24 * sin θ ≤ 25 := by
      linarith only [hsq, sq_nonneg (-7 * cos θ + 24 * sin θ - 25)]
    rw [show π ^ 2 * (1 - cos θ) / (2 * (4 * π / 5)) = 5 * π / 8 * (1 - cos θ) by
      field_simp; ring]
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  · field_simp
    ring

/-- Increasing just the density at fixed decay rate breaks the hypothesis. -/
theorem sector_reject : ¬ Indicator (4 * π / 5) (4 * π / 5) (4 / 5) := by
  intro h
  have hp := Real.pi_pos
  have h₁ : 0 < 4 * π / 5 := by positivity
  have h₂ : (4 * π / 5) * (4 * π / 5) / π ^ 2 + (4 / 5 : ℝ) * (4 / 5) ≤ 1 :=
    paired_density h₁ h₁ (by norm_num) (by norm_num) h h
  rw [show (4 * π / 5) * (4 * π / 5) / π ^ 2 = 16 / 25 by field_simp; norm_num] at h₂
  norm_num at h₂

end Sharpness

#print axioms Sharpness.upper_semicircle
#print axioms Sharpness.one_density
#print axioms Sharpness.paired_density
#print axioms Sharpness.clamped_gap

#print axioms Sharpness.sector_witness
#print axioms Sharpness.sector_reject
