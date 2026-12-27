import GeoRotate

/-! The radial differential equation for directional averages. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

open Finset
variable {e v : Space d}
def moment (e v : Space d) (t : ℝ) := ∫ x, Real.cos (t * proj e x) * (proj v x)^2 ∂μ d

theorem imoment (e : Space d) (hv : ‖v‖ = 1) (t : ℝ) :
    Integrable (fun x => Real.cos (t * proj e x) * (proj v x)^2) (μ d) := by
  have hp := proj_meas e
  have hq := proj_meas v
  refine (iconst d 1).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (proj v x))]
  exact (mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)).trans (sq_le hv x)

theorem tangential (he : ‖e‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪e,v⟫ = 0) (t : ℝ) :
    t * moment e v t + slope e t = 0 := by
  rw [← velocity_zero he hv ho t,moment,slope,← integral_const_mul,
    ← integral_add ((imoment e hv t).const_mul t) (islope he t)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [velocity,zero_mul,add_zero,sub_zero]
  ring

theorem parallel (e : Space d) (t : ℝ) : moment e e t = -bend e t := by
  simp only [moment,bend,neg_mul,integral_neg,neg_neg]

abbrev frame (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ
theorem unit (i : Fin d) : ‖frame d i‖ = 1 := (frame d).orthonormal.1 i

theorem parseval (x : Space d) (hx : x ≠ 0) :
    ∑ j, (proj (frame d j) x)^2 = 1 := by
  have h := (frame d).sum_sq_norm_inner_right x
  simp only [Real.norm_eq_abs,sq_abs] at h
  simp only [proj,div_pow,← Finset.sum_div,h,div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]

theorem trace (i : Fin d) (t : ℝ) :
    ∑ j, moment (frame d i) (frame d j) t = wave (frame d i) t := by
  unfold moment wave
  rw [← integral_finsetSum _ (fun j _ => imoment _ (unit j) t)]
  have : Nonempty (Fin d) := ⟨i⟩
  refine integral_congr_ae ?_
  have hn : ∀ᵐ x ∂(volume : Measure (Space d)), x ≠ 0 := by
    simp only [ae_iff,ne_eq,not_not]
    exact measure_singleton _
  filter_upwards [ae_restrict_of_ae (s:=ball 0 1) hn] with x hx
  rw [← Finset.mul_sum,parseval x hx,mul_one]

theorem ode (i : Fin d) (t : ℝ) :
    t * bend (frame d i) t + (d-1:ℝ) * slope (frame d i) t +
      t * wave (frame d i) t = 0 := by
  let e := frame d i
  have h : ∑ j : Fin d, (t * moment e (frame d j) t + slope e t) =
      t * moment e e t + slope e t := by
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      exact tangential (unit i) (unit j) ((frame d).orthonormal.2 hj.symm) t
    · simp
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,parallel] at h
  dsimp only [e] at h
  rw [trace] at h
  linarith

#print axioms ode
end Sharpness.Packing.Angular
