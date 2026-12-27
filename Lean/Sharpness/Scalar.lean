import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Weighted moment estimates in Section 6

Here x and y are nonnegative squared radii. No exponential integrability
is assumed. The cutoffs are bounded for each n and monotone in x.
-/

set_option autoImplicit false

namespace Sharpness

/-- The height n+1 cutoff in the mixed moment estimates. -/
noncomputable def cutoff (τ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min (Real.exp (τ * x)) (n + 1 : ℝ)

theorem cutoff_nonneg (τ : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ cutoff τ n x :=
  le_min (Real.exp_pos _).le (by positivity)

theorem moment_cutoff_mono {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) : Monotone (cutoff τ n) := by
  intro x y hxy
  exact min_le_min (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hτ)) le_rfl

/-- The term used to control both possible mixed moments at a fixed cutoff. -/
theorem mixed_dominated {x y z H : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hH : z ≤ H) :
    ‖x^3 * y^2 * z‖ ≤ (x^5 + y^5) * H := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul _ hH hz (by positivity)
  rcases le_total x y with h | h
  · calc
      x^3 * y^2 ≤ y^3 * y^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h 3) (sq_nonneg _)
      _ = y^5 := by ring
      _ ≤ x^5 + y^5 := le_add_of_nonneg_left (by positivity)
  · calc
      x^3 * y^2 ≤ x^3 * x^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h 2) (by positivity)
      _ = x^5 := by ring
      _ ≤ x^5 + y^5 := le_add_of_nonneg_right (by positivity)

/-- Simultaneous cancellation. No sign hypothesis on x,y is needed here. -/
theorem mixed_swap (x y : ℝ) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    y^3 * x^2 * φ x + x^3 * y^2 * φ y ≤ x^3 * y^2 * φ x + y^3 * x^2 * φ y := by
  have h : 0 ≤ (x - y) * (φ x - φ y) := by
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hφ h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hφ h))
  apply sub_nonneg.mp
  calc
    0 ≤ (x * y)^2 * ((x - y) * (φ x - φ y)) := mul_nonneg (sq_nonneg _) h
    _ = _ := by ring

/-- The four row inequalities yield a uniform fifth-moment bound.
x,y denote the two diagonal mixed integrals, m,n the crossed ones, f,g
the truncated pure moments. E is one common bound for the four errors. -/
theorem mixed_gain {x y m n f g s c E : ℝ} (hs : 1 < s) (hc : 0 < c)
    (h₁ : s * x ≤ m + E) (h₂ : s * y ≤ n + E)
    (h₃ : c * f ≤ x + E) (h₄ : c * g ≤ y + E) (h : m + n ≤ x + y) :
    f + g ≤ (2 * E / (s - 1) + 2 * E) / c := by
  have hxy : x + y ≤ 2 * E / (s - 1) := by
    apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
    linarith only [h, h₁, h₂]
  apply (le_div_iff₀ hc).mpr
  linarith only [hxy, h₃, h₄]

/-- Distinct radii, nonconstant weights, strict gain and finite error. -/
theorem mixed_example :
    (2:ℝ) * 8 ≤ 16 + 48 ∧ (2:ℝ) * 32 ≤ 16 + 48 ∧
    (1/8:ℝ) * 2 ≤ 8 + 48 ∧ (1/8:ℝ) * 128 ≤ 32 + 48 ∧
    (16:ℝ) + 16 ≤ 8 + 32 ∧
    (2:ℝ) + 128 ≤ (2 * 48 / (2 - 1) + 2 * 48) / (1 / 8) := by
  norm_num

/-- Reversing the weights at x=1, y=2 breaks the comparison. -/
theorem reversed_cutoff_fails :
    ¬ ((2:ℝ)^3 * 1^2 * 2 + 1^3 * 2^2 * 1 ≤ 1^3 * 2^2 * 2 + 2^3 * 1^2 * 1) := by
  norm_num

end Sharpness

#print axioms Sharpness.mixed_dominated
#print axioms Sharpness.mixed_swap
#print axioms Sharpness.mixed_gain
#print axioms Sharpness.mixed_example
#print axioms Sharpness.reversed_cutoff_fails
