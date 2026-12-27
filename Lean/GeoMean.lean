import GeoScaled

/-! Spherical representation of a radial Fourier transform. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

def freq (w : Space d) : ℝ := 2*π*‖w‖
def avg (f : Space d → ℂ) (e : Space d) (t : ℝ) :=
  ∫ w, wave e (t*freq w) * (f w).re
def profile (f : Space d → ℂ) (e : Space d) (t : ℝ) := (f (t • e)).re

theorem plain (hc : Continuous f) (hi : Integrable f) (hr : ∀ w, (f w).im = 0)
    (x : Space d) :
    (∫ w, Real.cos (2*π*⟪w,x⟫) * (f w).re) = (𝓕 f x).re := by
  have hp : Integrable (fun w => phase w x * f w) := by
    refine hi.norm.mono' (by apply Continuous.aestronglyMeasurable; unfold phase;fun_prop) (.of_forall fun w => ?_)
    simp [phase,Complex.norm_exp]
  have eq : (∫ w, phase w x * f w) = 𝓕 f x := by
    rw [Real.fourier_eq']
    simp only [smul_eq_mul,phase]
  refine Eq.trans ?_ ((integral_re hp).trans (congrArg Complex.re eq))
  refine integral_congr_ae (.of_forall fun w => ?_)
  change Real.cos (2*π*⟪w,x⟫) * (f w).re = (phase w x * f w).re
  rw [Complex.mul_re,hr,mul_zero,sub_zero,phase,Complex.exp_ofReal_mul_I_re,neg_mul,neg_mul,
    Real.cos_neg]

theorem freq_nn (w : Space d) : 0 ≤ freq w := by unfold freq;positivity

theorem coords (i : Fin d) (w : Space d) :
    ∃ v : Space d, ‖v‖ = 1 ∧ w = ‖w‖ • v := by
  by_cases h : w = 0
  · exact ⟨frame d i,unit i,by simp [h]⟩
  have h' := norm_ne_zero_iff.mpr h
  refine ⟨‖w‖⁻¹ • w,?_,(smul_inv_smul₀ h' w).symm⟩
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ h']

theorem proj_multiple {w v : Space d} (hw : w = ‖w‖ • v) (t : ℝ) (x : Space d) :
    t*(2*π)*proj w x = t*freq w*proj v x := by
  have h : proj w x = ‖w‖ * proj v x := by
    calc
      _ = proj (‖w‖ • v) x := congrArg (fun u => proj u x) hw
      _ = _ := by rw [proj,proj,real_inner_smul_left,mul_div_assoc]
  rw [h,freq]
  ring

theorem inner_avg (i : Fin d) (t : ℝ) (w : Space d) :
    (∫ x, Real.cos (t*(2*π)*proj w x) ∂μ d) = wave (frame d i) (t*freq w) := by
  obtain ⟨v,hv,hw⟩ := coords i w
  calc
    _ = wave v (t*freq w) := integral_congr_ae
      (.of_forall fun x => congrArg Real.cos (proj_multiple hw t x))
    _ = wave (frame d i) (t*freq w) := wave_radial (t*freq w) (hv.trans (unit i).symm)

theorem radial_mean (hc : Continuous f) (hi : Integrable f) (hr : ∀ w, (f w).im = 0)
    (h : Function.IsRadial (𝓕 f)) (i : Fin d) (t : ℝ) :
    vol d 1 * profile (𝓕 f) (frame d i) t = avg f (frame d i) t := by
  let K (x w : Space d) := Real.cos (t*(2*π)*proj w x) * (f w).re
  have hk : Integrable (Function.uncurry K) ((μ d).prod volume) := by
    refine ((iconst d 1).mul_prod hi.norm).mono' ?_ (.of_forall fun ⟨x,w⟩ => ?_)
    · simp only [K,proj]
      apply Measurable.aestronglyMeasurable
      fun_prop
    · simp only [Function.uncurry,K,one_mul,Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (Complex.abs_re_le_norm _)
  have h1 (x : Space d) (hx : x ≠ 0) :
      (∫ w, K x w) = profile (𝓕 f) (frame d i) t := by
    have hx' : ‖(t / ‖x‖) • x‖ = ‖t • frame d i‖ := by
      rw [norm_smul,norm_smul,unit,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_norm,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
    rw [profile,← h hx',← plain hc hi hr]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [K,proj,real_inner_smul_right]
    ring_nf
  have h2 (w : Space d) :
      (∫ x, K x w ∂μ d) = wave (frame d i) (t*freq w) * (f w).re := by
    unfold K
    rw [integral_mul_const,inner_avg i]
  have : Nonempty (Fin d) := ⟨i⟩
  have hn : ∀ᵐ x ∂(volume : Measure (Space d)), x ≠ 0 := by
    simp only [ae_iff,ne_eq,not_not]
    exact measure_singleton _
  have hh : (∫ x, ∫ w, K x w ∂volume ∂μ d) = (∫ _ : Space d,
      profile (𝓕 f) (frame d i) t ∂μ d) :=
    integral_congr_ae ((ae_restrict_of_ae hn).mono h1)
  rw [integral_const,smul_eq_mul,Measure.real,μ,Measure.restrict_apply_univ] at hh
  exact hh.symm.trans ((integral_integral_swap hk).trans (integral_congr_ae (.of_forall h2)))

#print axioms radial_mean
end Sharpness.Packing.Angular
