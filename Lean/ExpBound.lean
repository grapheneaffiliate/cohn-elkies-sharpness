import ExpGate

/-! Integration of one signed row against every cutoff, with a common finite bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {α β p q : ℝ}
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def weightedRow (f : Space d → ℂ) (s c α : ℝ) (n : ℕ) (z : Space d × Space d) :=
  cap α n z.1 * row f s c z.1 z.2

theorem weighted_int (h : Side f g) (h' : Side g f) (s c α : ℝ) (n : ℕ) :
    Integrable (weightedRow f s c α n) (pairVol d) :=
  cap_prod (row_int h h' s c) α n

theorem weighted_eval (h : Side f g) (h' : Side g f) (s c α : ℝ) (n : ℕ) :
    (∫ z, weightedRow f s c α n z ∂pairVol d) =
      ∫ y, cap α n y * (∫ ξ, row f s c y ξ) := by
  rw [integral_prod _ (weighted_int h h' _ _ _ _)]
  simp only [weightedRow,integral_const_mul]

theorem Estimate.cap_bound_row (p : Estimate f s c R b C) (hα : 0 < α) (n : ℕ)
    (y : Space d) (hi : Integrable (row f s c y)) :
    cap α n y * (∫ ξ, row f s c y ξ) ≤
      Real.exp (α*R^2) * |∫ ξ, row f s c y ξ| + C * heat (b-α) y := by
  have hh := cap_pos α n y
  have he := p.factor
  rcases le_total ‖y‖ R with h|h
  · have hv := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hc := (cap_le α n y).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv hα.le))
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hh.le).trans
      ((mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg he (heat_pos _ _).le)))
  refine (mul_le_mul_of_nonneg_left (p.upper y h hi) hh.le).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))
  refine (mul_le_mul_of_nonneg_right (cap_le α n y) (mul_nonneg he (heat_pos _ _).le)).trans ?_
  rw [mul_left_comm,heat,heat,U,← Real.exp_add,show α*‖y‖^2 + -b*‖y‖^2 = -(b-α)*‖y‖^2 by ring]

theorem Estimate.uniform (p : Estimate f s c R b C) (h : Side f g) (h' : Side g f)
    (hα : 0 < α) (hb : α < b) :
    ∃ B : ℝ, ∀ n, (∫ z, weightedRow f s c α n z ∂pairVol d) ≤ B := by
  let F := fun y => ∫ ξ, row f s c y ξ
  have hi : Integrable F := (row_int h h' s c).integral_prod_left
  have hj := (hi.abs.const_mul (Real.exp (α*R^2))).add
    ((heat_int d (sub_pos.mpr hb)).const_mul C)
  refine ⟨∫ y, Real.exp (α*R^2)*|F y| + C*heat (b-α) y,fun n => ?_⟩
  rw [weighted_eval h h']
  refine integral_mono_ae (cap_int hi α n) hj ?_
  exact (row_int h h' s c).prod_right_ae.mono fun y hy => p.cap_bound_row hα n y hy


#print axioms weighted_eval
#print axioms Estimate.cap_bound_row
#print axioms Estimate.uniform
end Sharpness.Packing.Window
