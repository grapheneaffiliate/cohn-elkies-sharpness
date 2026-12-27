import Sharpness.Scalar
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# From truncated mixed moments to exponential integrability

The input comprises nonnegative measurable coordinates U,W, a finite
positive measure, two ordinary fifth moments, and the integrated row
bounds from §6.4 for each *bounded* multiplier. The conclusion is
integrability with the full exponential. All mixed terms at finite
cutoff are first shown integrable, so the default value of a Bochner
integral of a nonintegrable function plays no part.
-/

set_option autoImplicit false
open MeasureTheory Filter

namespace Sharpness

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {U W Z : Ω → ℝ} {τ s c E : ℝ}

/-- The mixed term: the third argument chooses the cutoff coordinate. -/
noncomputable def mixed (U W Z : Ω → ℝ) (τ : ℝ) (n : ℕ) (x : Ω) : ℝ :=
  U x ^ 3 * W x ^ 2 * cutoff τ n (Z x)

theorem mixed_measurable (mU : Measurable U) (mW : Measurable W) (mZ : Measurable Z)
    (τ : ℝ) (n : ℕ) : Measurable (mixed U W Z τ n) := by
  have h : Measurable (fun x => Real.exp (τ * Z x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul mZ)
  exact ((mU.pow_const 3).mul (mW.pow_const 2)).mul (h.min measurable_const)

theorem mixed_integrable (mU : Measurable U) (mW : Measurable W) (mZ : Measurable Z)
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (iU : Integrable (fun x => U x ^ 5) μ) (iW : Integrable (fun x => W x ^ 5) μ)
    (τ : ℝ) (n : ℕ) : Integrable (mixed U W Z τ n) μ := by
  refine ((iU.add iW).mul_const (n + 1 : ℝ)).mono'
    (mixed_measurable mU mW mZ τ n).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x =>
    mixed_dominated (hU x) (hW x) (cutoff_nonneg τ n (Z x)) (min_le_right _ _)

/-- A single orientation of the two row estimates after multiplication
by U² φ(U) and U³ φ(U), respectively, and integration. -/
def Rows (μ : Measure Ω) (U W : Ω → ℝ) (τ s c E : ℝ) : Prop :=
  ∀ n : ℕ,
    s * (∫ x, mixed U W U τ n x ∂μ) ≤ (∫ x, mixed W U U τ n x ∂μ) + E ∧
    c * (∫ x, U x ^ 5 * cutoff τ n (U x) ∂μ) ≤ (∫ x, mixed U W U τ n x ∂μ) + E

/-- Monotonicity of the same multiplier in both coordinates supplies
the only inequality comparing the cross terms. -/
theorem integral_swap (mU : Measurable U) (mW : Measurable W)
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (iU : Integrable (fun x => U x ^ 5) μ) (iW : Integrable (fun x => W x ^ 5) μ)
    (hτ : 0 ≤ τ) (n : ℕ) :
    (∫ x, mixed W U U τ n x ∂μ) + (∫ x, mixed U W W τ n x ∂μ) ≤
    (∫ x, mixed U W U τ n x ∂μ) + (∫ x, mixed W U W τ n x ∂μ) := by
  have hu := mixed_integrable mW mU mU hW hU iW iU τ n
  have hw := mixed_integrable mU mW mW hU hW iU iW τ n
  have fu := mixed_integrable mU mW mU hU hW iU iW τ n
  have fw := mixed_integrable mW mU mW hW hU iW iU τ n
  rw [← integral_add hu hw, ← integral_add fu fw]
  exact integral_mono (hu.add hw) (fu.add fw) fun x => mixed_swap (U x) (W x) (moment_cutoff_mono hτ n)

/-- A uniform weighted fifth moment bound for either coordinate. -/
theorem uniform_fifth (mU : Measurable U) (mW : Measurable W)
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (iU : Integrable (fun x => U x ^ 5) μ) (iW : Integrable (fun x => W x ^ 5) μ)
    (hτ : 0 ≤ τ) (hs : 1 < s) (hc : 0 < c)
    (R : Rows μ U W τ s c E) (S : Rows μ W U τ s c E) (n : ℕ) :
    (∫ x, U x ^ 5 * cutoff τ n (U x) ∂μ) ≤ (2 * E / (s - 1) + 2 * E) / c := by
  have hx := integral_swap mU mW hU hW iU iW hτ n
  have hb := mixed_gain hs hc (R n).1 (S n).1 (R n).2 (S n).2 hx
  have hw : 0 ≤ ∫ x, W x ^ 5 * cutoff τ n (W x) ∂μ :=
    integral_nonneg fun x => mul_nonneg (pow_nonneg (hW x) 5) (cutoff_nonneg _ _ _)
  exact (le_add_of_nonneg_right hw).trans hb

/-- Monotone convergence for these concrete cutoffs. Each point is
eventually left fixed. No majorant for the full exponential is used. -/
theorem remove_cutoff {B : ℝ} (mU : Measurable U) (hU : 0 ≤ U)
    (iU : Integrable (fun x => U x ^ 5) μ)
    (bound : ∀ n : ℕ, (∫ x, U x ^ 5 * cutoff τ n (U x) ∂μ) ≤ B) :
    Integrable (fun x => U x ^ 5 * Real.exp (τ * U x)) μ := by
  let f (n : ℕ) (x : Ω) := U x ^ 5 * cutoff τ n (U x)
  have hi (n : ℕ) : Integrable (f n) μ := by
    have e : f n = mixed U U U τ n := by
      funext x
      dsimp [mixed, f]
      ring
    rw [e]
    exact mixed_integrable mU mU mU hU hU iU iU τ n
  have hn (n : ℕ) (x : Ω) : 0 ≤ f n x :=
    mul_nonneg (pow_nonneg (hU x) 5) (cutoff_nonneg _ _ _)
  have me : Measurable (fun x => Real.exp (τ * U x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul mU)
  have fm (n : ℕ) : Measurable (fun x => ENNReal.ofReal (f n x)) :=
    ((mU.pow_const 5).mul (me.min measurable_const)).ennreal_ofReal
  have mo : Monotone (fun n x => ENNReal.ofReal (f n x)) := by
    intro n k hnk x
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (add_le_add_left (Nat.cast_le.mpr hnk) 1)) (pow_nonneg (hU x) 5))
  refine ⟨((mU.pow_const 5).mul me).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      mul_nonneg (pow_nonneg (hU x) 5) (Real.exp_pos _).le)).mpr ?_⟩
  have hs (x : Ω) :
      ENNReal.ofReal (U x ^ 5 * Real.exp (τ * U x)) = ⨆ n, ENNReal.ofReal (f n x) := by
    apply le_antisymm
    · obtain ⟨n, hn'⟩ := exists_nat_ge (Real.exp (τ * U x))
      refine le_iSup_of_le n ?_
      have eq : cutoff τ n (U x) = Real.exp (τ * U x) :=
        min_eq_left (hn'.trans (le_add_of_nonneg_right zero_le_one))
      simp only [f, eq, le_refl]
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg (hU x) 5))
  simp_rw [hs]
  rw [lintegral_iSup fm mo]
  refine lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top (r := B))
  intro n
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))]
  exact ENNReal.ofReal_le_ofReal (bound n)

/-- The unweighted exponential follows by splitting at one. -/
theorem exp_of_weighted [IsFiniteMeasure μ] (mU : Measurable U) (hU : 0 ≤ U)
    (hτ : 0 ≤ τ) (h : Integrable (fun x => U x ^ 5 * Real.exp (τ * U x)) μ) :
    Integrable (fun x => Real.exp (τ * U x)) μ := by
  have me : Measurable (fun x => Real.exp (τ * U x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul mU)
  refine ((integrable_const (Real.exp τ)).add h).mono' me.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total (U x) 1 with hx | hx
  · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_right hτ hx)).trans
      (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (hU x) _) (Real.exp_pos _).le))
  · exact (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hx)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Integral-level form of the two-sided implication in §6.4. -/
theorem exponential_integrability [IsFiniteMeasure μ] (mU : Measurable U) (mW : Measurable W)
    (hU : 0 ≤ U) (hW : 0 ≤ W)
    (iU : Integrable (fun x => U x ^ 5) μ) (iW : Integrable (fun x => W x ^ 5) μ)
    (hτ : 0 < τ) (hs : 1 < s) (hc : 0 < c)
    (R : Rows μ U W τ s c E) (S : Rows μ W U τ s c E) :
    Integrable (fun x => Real.exp (τ * U x)) μ ∧ Integrable (fun x => Real.exp (τ * W x)) μ :=
  ⟨exp_of_weighted mU hU hτ.le (remove_cutoff mU hU iU
    (uniform_fifth mU mW hU hW iU iW hτ.le hs hc R S)),
   exp_of_weighted mW hW hτ.le (remove_cutoff mW hW iW
    (uniform_fifth mW mU hW hU iW iU hτ.le hs hc S R))⟩

end Sharpness

#print axioms Sharpness.mixed_integrable
#print axioms Sharpness.integral_swap
#print axioms Sharpness.uniform_fifth
#print axioms Sharpness.remove_cutoff
#print axioms Sharpness.exp_of_weighted
#print axioms Sharpness.exponential_integrability
