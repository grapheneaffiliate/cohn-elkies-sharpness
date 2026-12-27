import GeoWave

/-! Differentiate the integral of an odd function along a moving normal. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

variable {e v : Space d}
def turning (t u a b : ℝ) := Real.sin (t*a+u*b) * (t*b-u*a)
def velocity (t u a b : ℝ) :=
  Real.cos (t*a+u*b) * b * (t*b-u*a) + Real.sin (t*a+u*b) * (-a)

theorem turn_deriv (t u a b : ℝ) :
    HasDerivAt (fun w => turning t w a b) (velocity t u a b) u := by
  unfold turning velocity
  simpa only [one_mul,zero_add,zero_sub,Pi.add_apply,Pi.sub_apply,Pi.mul_apply] using!
    (((hasDerivAt_const u (t*a)).add ((hasDerivAt_id' u).mul_const b)).sin.mul
    ((hasDerivAt_const u (t*b)).sub ((hasDerivAt_id' u).mul_const a)))

theorem turn_norm (t u a b : ℝ) (hu : |u| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖velocity t u a b‖ ≤ |t| + 1 + 1 := by
  have h₁ : |Real.cos (t*a+u*b) * b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hb
  have h₂ : |t*b-u*a| ≤ |t|+1 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hb
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hu
  rw [Real.norm_eq_abs,velocity]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans h₂
  · rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans ha

theorem turn_zero (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e,v⟫ = 0) (t u : ℝ) :
    (∫ x, turning t u (proj e x) (proj v x) ∂μ d) = 0 := by
  have h : ⟪t • e + u • v,t • v - u • e⟫ = 0 := by
    have h' : ⟪v,e⟫ = 0 := by rw [real_inner_comm,ho]
    simp [inner_sub_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
      he,hv,ho,h']
    ring
  have hs (x : Space d) : proj (t • e + u • v) x = t * proj e x + u * proj v x := by
    simp only [proj,inner_add_left,real_inner_smul_left,add_div,mul_div_assoc]
  have hk (x : Space d) : proj (t • v - u • e) x = t * proj v x - u * proj e x := by
    simp only [proj,inner_sub_left,real_inner_smul_left,sub_div,mul_div_assoc]
  simpa only [hs,hk,turning] using cross_zero h

theorem velocity_zero (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e,v⟫ = 0) (t : ℝ) :
    (∫ x, velocity t 0 (proj e x) (proj v x) ∂μ d) = 0 := by
  have hp := proj_meas e
  have hq := proj_meas v
  have hi : Integrable (fun x => turning t 0 (proj e x) (proj v x)) (μ d) := by
    refine (iconst d |t|).mono' (by unfold turning;fun_prop) (.of_forall fun x => ?_)
    rw [turning,zero_mul,zero_mul,sub_zero,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (proju hv x))
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u x => turning t u (proj e x) (proj v x))
    (F':=fun u x => velocity t u (proj e x) (proj v x))
    (s:=ball 0 1) (x₀:=0) (ball_mem_nhds _ one_pos)
    (.of_forall fun _ => by unfold turning;fun_prop) hi (by unfold velocity;fun_prop)
    (.of_forall fun x u hu => turn_norm t u _ _ (by simpa [Real.dist_eq] using
      (show dist u 0 ≤ 1 from (mem_ball.mp hu).le)) (proju he x) (proju hv x))
    (iconst d (|t|+1+1)) (.of_forall fun x u _ => turn_deriv t u _ _)).2
  simp only [turn_zero he hv ho] at hh
  exact hh.unique (hasDerivAt_const _ _)

#print axioms velocity_zero
end Sharpness.Packing.Angular
