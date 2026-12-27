import GeoAngle

/-! Smoothness of the angular average. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

variable {e : Space d}

theorem iconst (d : ℕ) (a : ℝ) : Integrable (fun _ => a) (μ d) :=
  integrableOn_const measure_ball_lt_top.ne

theorem proju (he : ‖e‖ = 1) (x : Space d) : |proj e x| ≤ 1 :=
  (proj_le _ _).trans_eq he

theorem sq_le (he : ‖e‖ = 1) (x : Space d) : (proj e x)^2 ≤ 1 := by
  simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (proju he x) 2

theorem slope_le (he : ‖e‖ = 1) (x : Space d) (t : ℝ) :
    ‖-Real.sin (t * proj e x) * proj e x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_mul,abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (proju he x)

theorem bend_le (he : ‖e‖ = 1) (x : Space d) (t : ℝ) :
    ‖-Real.cos (t * proj e x) * proj e x ^ 2‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (proj e x))]
  exact (mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)).trans (sq_le he x)

theorem iwave (e : Space d) (t : ℝ) :
    Integrable (fun x => Real.cos (t * proj e x)) (μ d) := by
  refine (iconst d 1).mono' (by have := proj_meas e; fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem islope (he : ‖e‖ = 1) (t : ℝ) :
    Integrable (fun x => -Real.sin (t * proj e x) * proj e x) (μ d) :=
  (iconst d 1).mono' (by have := proj_meas e;fun_prop) (.of_forall fun x => slope_le he x t)

theorem ibend (he : ‖e‖ = 1) (t : ℝ) :
    Integrable (fun x => -Real.cos (t * proj e x) * (proj e x)^2) (μ d) :=
  (iconst d 1).mono' (by have := proj_meas e;fun_prop) (.of_forall fun x => bend_le he x t)

theorem dwave (he : ‖e‖ = 1) (t : ℝ) : HasDerivAt (wave e) (slope e t) t := by
  have hp := proj_meas e
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t x => Real.cos (t * proj e x))
    (F':=fun t x => -Real.sin (t * proj e x) * proj e x)
    (s:=Set.univ) (x₀:=t) (by simp)
    (.of_forall fun _ => by fun_prop) (iwave e t) (by fun_prop)
    (.of_forall fun x s _ => slope_le he x s) (iconst d 1) (.of_forall ?_)).2
  intro x a _
  simpa only [id_eq,one_mul] using ((hasDerivAt_id' a).mul_const (proj e x)).cos

theorem dslope (he : ‖e‖ = 1) (t : ℝ) : HasDerivAt (slope e) (bend e t) t := by
  have hp := proj_meas e
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t x => -Real.sin (t * proj e x) * proj e x)
    (F':=fun t x => -Real.cos (t * proj e x) * (proj e x)^2)
    (s:=Set.univ) (x₀:=t) (by simp)
    (.of_forall fun _ => by fun_prop) (islope he t) (by fun_prop)
    (.of_forall fun x s _ => bend_le he x s) (iconst d 1) (.of_forall ?_)).2
  intro x a _
  convert (((hasDerivAt_id' a).mul_const (proj e x)).sin.neg.mul_const (proj e x)) using 1
  ring

#print axioms dwave
#print axioms dslope
end Sharpness.Packing.Angular
