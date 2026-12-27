import GeoMean

/-! Differentiating radial profiles away from the origin requires no moment assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

theorem vpos (d : ℕ) : 0 < vol d 1 :=
  ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) one_pos).ne' measure_ball_lt_top.ne

theorem abs_wave (e : Space d) (t : ℝ) : |wave e t| ≤ vol d 1 := by
  rw [← Real.norm_eq_abs,wave]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono (iwave e t).norm (iconst d 1) (fun x => by
    simp only [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [integral_const,Measure.real,μ,Measure.restrict_apply_univ,smul_eq_mul,mul_one] at h
  exact h

def velocityAvg (e : Space d) (f : Space d → ℂ) (t : ℝ) (w : Space d) :=
  slope e (t*freq w) * freq w * (f w).re

theorem velocity_bound {C : ℝ} {e : Space d} (hC : 0 < C)
    (h : ∀ u : ℝ, 0 ≤ u → |u * slope e u| ≤ C) {r t : ℝ} (hr : 0 < r) (ht : r/2 < t)
    (f : Space d → ℂ) (w : Space d) :
    ‖velocityAvg e f t w‖ ≤ C / (r/2) * ‖f w‖ := by
  have ht' := (half_pos hr).trans ht
  have h₁ : |slope e (t*freq w) * freq w| ≤ C / t := by
    rw [le_div_iff₀ ht']
    calc
      _ = |t * freq w * slope e (t*freq w)| := by
        rw [show t * freq w * slope e (t*freq w) = slope e (t*freq w) * freq w * t by ring,
          abs_mul _ t,abs_of_pos ht']
      _ ≤ C := h _ (mul_nonneg ht'.le (freq_nn w))
  rw [velocityAvg,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (h₁.trans (div_le_div_of_nonneg_left hC.le (half_pos hr) ht.le))
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)

theorem davg (hd : 5 ≤ d) (hc : Continuous f) (hi : Integrable f)
    (i : Fin d) (hr : 0 < r) :
    Integrable (velocityAvg (frame d i) f r) ∧
    HasDerivAt (avg f (frame d i)) (∫ w, velocityAvg (frame d i) f r w) r := by
  have hw : Continuous (wave (frame d i)) :=
    continuous_iff_continuousAt.mpr fun t => (dwave (unit i) t).continuousAt
  have hs : Continuous (slope (frame d i)) :=
    continuous_iff_continuousAt.mpr fun t => (dslope (unit i) t).continuousAt
  have hf : Continuous (freq (d:=d)) := by unfold freq;fun_prop
  obtain ⟨C,hC,h⟩ := global_bounds hd i
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t w => wave (frame d i) (t*freq w) * (f w).re) (F':=velocityAvg (frame d i) f)
    (x₀:=r) (s:=Set.Ioi (r/2)) (lt_mem_nhds (half_lt_self hr))
    (.of_forall fun _ => by fun_prop) ?_ (by unfold velocityAvg;fun_prop)
    (.of_forall fun w t ht => velocity_bound hC (fun u hu => (h u hu).1) hr ht f w)
    (hi.norm.const_mul (C/(r/2))) (.of_forall ?_)
  · refine (hi.norm.const_mul (vol d 1)).mono' (by fun_prop) (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (abs_wave _ _) (Complex.abs_re_le_norm _) (abs_nonneg _) (vpos d).le
  · intro w t _
    simpa only [velocityAvg,one_mul,Function.comp_def] using!
      (((dwave (unit i) (t*freq w)).comp t ((hasDerivAt_id' t).mul_const (freq w))).mul_const
        (f w).re)

theorem dprofile (hd : 5 ≤ d) (hc : Continuous f) (hi : Integrable f) (hr : ∀ w, (f w).im = 0)
    (h : Function.IsRadial (𝓕 f)) (i : Fin d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (profile (𝓕 f) (frame d i))
      ((∫ w, velocityAvg (frame d i) f t w) / vol d 1) t := by
  have hh : profile (𝓕 f) (frame d i) = fun a => avg f (frame d i) a / vol d 1 := by
    funext a
    rw [← radial_mean hc hi hr h i a,mul_div_cancel_left₀ _ (vpos d).ne']
  rw [hh]
  exact (davg hd hc hi i ht).2.div_const _

#print axioms davg
#print axioms dprofile
end Sharpness.Packing.Angular
