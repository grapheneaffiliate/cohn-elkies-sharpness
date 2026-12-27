import Sharpness.Packing

/-!
# Mean interaction of a ball with itself

Change the outer variable to the unit ball. For every interior point
and every fixed displacement, the translated inner ball eventually
contains that displacement. Dominated convergence twice suffices.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open Filter MeasureTheory Metric
open scoped FourierTransform SchwartzMap Topology Pointwise
namespace Sharpness.Packing

variable {d : ℕ}

private def region (T : ℝ) (w : Space d) : Set (Space d) :=
  {z | T • w - z ∈ ball (0 : Space d) T}

private theorem region_meas (T : ℝ) (w : Space d) : MeasurableSet (region T w) :=
  measurableSet_ball.preimage (measurable_const.sub measurable_id)

private theorem cover {w : Space d} (hw : w ∈ ball (0 : Space d) 1) (z : Space d) :
    ∀ᶠ T : ℝ in atTop, z ∈ region T w := by
  have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
  filter_upwards [eventually_gt_atTop (‖z‖ / (1 - ‖w‖)), eventually_gt_atTop (0 : ℝ)]
    with T ht hp
  have h := (div_lt_iff₀ (sub_pos.mpr hw')).mp ht
  change T • w - z ∈ ball (0 : Space d) T
  rw [Metric.mem_ball, dist_zero_right]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_smul, Real.norm_of_nonneg hp.le]
  linarith

private def innerMean (g : Space d → ℝ) (T : ℝ) (w : Space d) : ℝ :=
  ∫ y in ball (0 : Space d) T, g (T • w - y)

private theorem inner_change (g : Space d → ℝ) (T : ℝ) (w : Space d) :
    innerMean g T w = ∫ z, (region T w).indicator g z := by
  unfold innerMean
  rw [← integral_indicator measurableSet_ball, ← integral_sub_left_eq_self _ volume (T • w)]
  apply integral_congr_ae
  filter_upwards with z
  simp [Set.indicator, region, sub_sub_cancel]

private theorem inner_bound (g : Space d → ℝ) (hg : Integrable g)
    (T : ℝ) (w : Space d) : ‖innerMean g T w‖ ≤ ∫ z, ‖g z‖ := by
  rw [inner_change]
  apply norm_integral_le_of_norm_le hg.norm
  filter_upwards with z
  by_cases h : z ∈ region T w <;> simp [h]

private theorem inner_limit (g : Space d → ℝ) (hg : Integrable g)
    (w : Space d) (hw : w ∈ ball (0 : Space d) 1) :
    Tendsto (fun T : ℝ => innerMean g T w) atTop (𝓝 (∫ z, g z)) := by
  simp_rw [inner_change]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖) _ _ hg.norm
  · filter_upwards with z
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [cover hw z] with T ht
    exact Set.indicator_of_mem ht _
  · filter_upwards with T
    exact (hg.indicator (region_meas T w)).aestronglyMeasurable
  · filter_upwards with T
    filter_upwards with z
    by_cases h : z ∈ region T w <;> simp [h]

theorem mean_limit (g : Space d → ℝ) (hg : Integrable g) (hc : Continuous g) :
    Tendsto (fun T : ℝ => ∫ w in ball (0 : Space d) 1, ∫ y in ball (0 : Space d) T,
      g (T • w - y)) atTop (𝓝 (∫ _w in ball (0 : Space d) 1, ∫ z, g z)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∫ z, ‖g z‖)
    ?_ ?_ (integrableOn_const measure_ball_lt_top.ne) ?_
  · filter_upwards with T
    have hh : StronglyMeasurable
        (Function.uncurry (fun w y : Space d => g (T • w - y))) := by
      apply Continuous.stronglyMeasurable
      have ht : Continuous (fun p : Space d × Space d => T • p.1 - p.2) := by fun_prop
      exact hc.comp ht
    exact hh.integral_prod_right.aestronglyMeasurable
  · filter_upwards with T
    exact ae_of_all _ (inner_bound g hg T)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    exact inner_limit g hg w hw

theorem bulk (d : ℕ) (_hd : 0 < d) (r : ℝ) {f : 𝓢(Space d, ℂ)}
    (_hf : HalfMass.Feasible f r) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      (∫ x in ball (0 : Space d) T, ∫ y in ball (0 : Space d) T, (f (x-y)).re) ≤
        (volume (ball (0 : Space d) T)).toReal * ((𝓕 f 0).re + ε) := by
  let g := fun z : Space d => (f z).re
  have hi := f.integrable (μ := (volume : Measure (Space d)))
  have hg : Integrable g := hi.re
  have h0 : (∫ z, g z) = (𝓕 f 0).re := by
    rw [← HalfMass.integral_at_zero]; exact integral_re hi
  have hl := mean_limit g hg (Complex.continuous_re.comp f.continuous)
  have hpos : 0 < volume.real (ball (0 : Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hlt : (∫ _w in ball (0 : Space d) 1, ∫ z, g z) <
      ∫ _w in ball (0 : Space d) 1, ((𝓕 f 0).re + ε) := by
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, h0]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ he) hpos
  filter_upwards [hl.eventually (gt_mem_nhds hlt), eventually_gt_atTop (0 : ℝ)] with T ht hT
  let Q := fun x : Space d => ∫ y in ball (0 : Space d) T, g (x - y)
  let c := (𝓕 f 0).re + ε
  change (∫ w in ball (0 : Space d) 1, Q (T • w)) <
     ∫ _w in ball (0 : Space d) 1, c at ht
  rw [Measure.setIntegral_comp_smul_of_pos volume Q _ hT,
      Measure.setIntegral_comp_smul_of_pos volume (fun _ : Space d => c) _ hT,
      smul_unitBall_of_pos hT, setIntegral_const c, smul_eq_mul,
      smul_eq_mul, smul_eq_mul] at ht
  exact ((mul_lt_mul_iff_right₀ (inv_pos.mpr (pow_pos hT _))).mp ht).le

#print axioms mean_limit
#print axioms bulk

end Sharpness.Packing
