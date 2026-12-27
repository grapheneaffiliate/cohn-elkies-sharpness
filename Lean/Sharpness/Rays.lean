import Sharpness.RealRates
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Exponential envelope and positive-axis decay

The two hypotheses describe ordinary pointwise bounds, with no
indicator inequality in the assumptions.
-/
set_option autoImplicit false

namespace Sharpness

open Real

/-- Pointwise exponential decay on the nonnegative real ray. -/
def Decays (F : ℂ → ℂ) (k : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ D * Real.exp (-k * x)

/-- The finite optimal decay exponent. It need not be attained. -/
def HasRate (F : ℂ → ℂ) (K : ℝ) : Prop :=
  (∀ k < K, Decays F k) ∧ (∀ k, Decays F k → k ≤ K)

/-- Global exponential growth supplied by a Gaussian Fourier partner. -/
def Envelope (F : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ m > C, ∃ M : ℝ, 1 ≤ M ∧ ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (m * (‖z‖ - z.re))

noncomputable def tilt (F : ℂ → ℂ) (k : ℝ) (z : ℂ) :=
  F z * Complex.exp (k * z)

/-- The sign of b picks the upper or lower sector. -/
noncomputable def twist (T : ℂ → ℂ) (b : ℝ) (z : ℂ) :=
  T z * Complex.exp (b * z * Complex.I)

theorem norm_tilt (F : ℂ → ℂ) (k : ℝ) (z : ℂ) :
    ‖tilt F k z‖ = ‖F z‖ * Real.exp (k * z.re) := by
  simp [tilt, Complex.norm_exp, Complex.mul_re]

theorem norm_twist (T : ℂ → ℂ) (b : ℝ) (z : ℂ) :
    ‖twist T b z‖ = ‖T z‖ * Real.exp (-(b * z.im)) := by
  simp [twist, Complex.norm_exp, Complex.mul_im]

theorem tilt_norm_real {F : ℂ → ℂ} {k D x : ℝ} :
    ‖tilt F k x‖ ≤ D ↔ ‖F x‖ ≤ D * Real.exp (-k * x) := by
  rw [norm_tilt, Complex.ofReal_re, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _)]

/-- Disks of a fixed relative radius around a positive real point
lie in the two sectors. This avoids any restriction to acute angles. -/
theorem disk_inside {θ : ℝ} (hθ : 0 < θ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (x : ℝ), 0 < x → ∀ z : ℂ,
      dist z (x : ℂ) ≤ ρ * x → |z.arg| ≤ θ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
    (Complex.continuousAt_arg Complex.one_mem_slitPlane) θ hθ
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between (lt_min hδ zero_lt_one)
  rw [lt_min_iff] at hρ'
  refine ⟨ρ, hρ, hρ'.2, ?_⟩
  intro x hx z hz
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hd : dist (z / (x : ℂ)) 1 < δ := by
    rw [dist_eq_norm, div_sub_one hxc, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hx, div_lt_iff₀ hx, ← dist_eq_norm]
    exact hz.trans_lt (mul_lt_mul_of_pos_right hρ'.1 hx)
  have ha := h hd
  rw [Complex.arg_div_ofReal z hx, Complex.arg_one, Real.dist_eq, sub_zero] at ha
  exact ha.le

/-- Bound for the twisted profile along an arbitrary ray in logarithmic
coordinates, when its angular exponent is nonpositive. -/
theorem twist_at_boundary {F : ℂ → ℂ} {k b m M : ℝ}
    (hg : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (m * (‖z‖ - z.re))) (hM : 0 ≤ M)
    {w : ℂ} (h : k * cos w.im + m * (1 - cos w.im) ≤ b * sin w.im) :
    ‖twist (tilt F k) b (Complex.exp w)‖ ≤ M := by
  let z := Complex.exp w
  have hsum : m * (‖z‖ - z.re) + k * z.re + -(b * z.im) ≤ 0 := by
    dsimp [z]
    rw [Complex.norm_exp, Complex.exp_re, Complex.exp_im]
    linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos w.re).le]
  rw [norm_twist, norm_tilt]
  calc
    _ ≤ M * Real.exp (m * (‖z‖ - z.re)) * Real.exp (k * z.re) *
        Real.exp (-(b * z.im)) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hg z) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = M * Real.exp (m * (‖z‖ - z.re) + k * z.re + -(b * z.im)) := by
      simp only [Real.exp_add, mul_assoc]
    _ ≤ M := mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr hsum)

/-- A bound suitable for the strip Phragmén–Lindelöf theorem. -/
theorem twist_growth {F : ℂ → ℂ} {k b m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hg : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (m * (‖z‖ - z.re))) (w : ℂ) :
    ‖twist (tilt F k) b (Complex.exp w)‖ ≤
      M * Real.exp ((2 * m + |k| + |b|) * Real.exp |w.re|) := by
  let z := Complex.exp w
  have hr : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hk : k * z.re ≤ |k| * ‖z‖ := by
    calc
      _ ≤ |k * z.re| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have hb : -(b * z.im) ≤ |b| * ‖z‖ := by
    calc
      _ ≤ |b * z.im| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)
  have hn : ‖z‖ ≤ Real.exp |w.re| := by
    dsimp [z]
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have hsum : m * (‖z‖ - z.re) + k * z.re + -(b * z.im) ≤
      (2 * m + |k| + |b|) * Real.exp |w.re| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
    linarith only [hk, hb, mul_le_mul_of_nonneg_left hr hm]
  rw [norm_twist, norm_tilt]
  calc
    _ ≤ M * Real.exp (m * (‖z‖ - z.re)) * Real.exp (k * z.re) *
        Real.exp (-(b * z.im)) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hg z) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = M * Real.exp (m * (‖z‖ - z.re) + k * z.re + -(b * z.im)) := by
      simp only [Real.exp_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hM

end Sharpness

#print axioms Sharpness.tilt_norm_real
#print axioms Sharpness.disk_inside
#print axioms Sharpness.twist_at_boundary
#print axioms Sharpness.twist_growth
