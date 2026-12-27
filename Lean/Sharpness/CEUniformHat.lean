import Sharpness.CETightLimit

/-! Tightness and a pointwise bound give convergence in integral norm,
hence uniform convergence on the whole Fourier side. -/
set_option autoImplicit false
open MeasureTheory Filter Metric
open scoped Topology FourierTransform
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ} {u : ℕ → Space d → ℂ} {v : Space d → ℂ}

theorem tight_L1 (hi : ∀ n, Integrable (u n)) (hc : ∀ n, Continuous (u n))
    (hv : Continuous v) (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hb : ∀ n x, ‖u n x‖ ≤ 2) (hm : MassTight u) :
    Integrable v ∧ Tendsto (fun n => ∫ x, ‖u n x - v x‖) atTop (𝓝 0) := by
  have hvi := (tight_limit hi hc hv ht hb hm).1
  have hvb (x) : ‖v x‖ ≤ 2 := le_of_tendsto (ht x).norm (.of_forall fun n => hb n x)
  refine ⟨hvi,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨B,_,hus⟩ := hm (ε/3) he
  let S := closedBall (0 : Space d) B
  have hs : MeasurableSet S := measurableSet_closedBall
  have hk : IsCompact S := isCompact_closedBall _ _
  have hvs : (∫ x in Sᶜ, ‖v x‖) ≤ ε/3 :=
    (mass_limit he.le (fun n => (hi n).integrableOn) hc hv ht hus).2
  have hloc : Tendsto (fun n => ∫ x in S, ‖u n x - v x‖) atTop (𝓝 0) := by
    rw [← integral_zero (α := Space d) (μ := volume.restrict S) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => 4)
      (fun n => ((hc n).sub hv).norm.aestronglyMeasurable)
      (integrableOn_const hk.measure_lt_top.ne) (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · rw [norm_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb n x,hvb x])
    · simpa using ((ht x).sub (tendsto_const_nhds (x := v x))).norm
  filter_upwards [hus,hloc.eventually (gt_mem_nhds he)] with n hn hsmall
  have ht' : (∫ x in Sᶜ, ‖u n x - v x‖) ≤ ε/3 + ε/3 := by
    have hi' : IntegrableOn (fun x => ‖u n x‖) Sᶜ := (hi n).norm.integrableOn
    have hv' : IntegrableOn (fun x => ‖v x‖) Sᶜ := hvi.norm.integrableOn
    refine (integral_mono ((hi n).sub hvi).norm.integrableOn (hi'.add hv')
      (fun x => norm_sub_le (u n x) (v x))).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi' hv']
    exact add_le_add hn hvs
  have hi'' : Integrable (fun x => ‖u n x - v x‖) := ((hi n).sub hvi).norm
  rw [dist_zero_right,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    ← integral_add_compl hs hi'']
  exact (add_lt_add_of_lt_of_le hsmall ht').trans_le (by linarith)

theorem fourier_distance_bound {f g : Space d → ℂ} (hf : Integrable f) (hg : Integrable g)
    (w : Space d) : dist (𝓕 f w) (𝓕 g w) ≤ ∫ x, ‖f x - g x‖ := by
  have hi (p : Space d → ℂ) (hp : Integrable p) :
      Integrable (fun x => phase x w * p x) := by
    have hm : Continuous (fun x => phase x w) := by unfold phase; fun_prop
    exact hp.norm.mono' (hm.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (.of_forall fun x => by simp [phase,Complex.norm_exp])
  have he (p : Space d → ℂ) : 𝓕 p w = ∫ x, phase x w * p x := by
    rw [Real.fourier_eq']
    simp only [phase,smul_eq_mul]
  rw [dist_eq_norm,he,he,← integral_sub (hi f hf) (hi g hg)]
  refine norm_integral_le_of_norm_le (hf.sub hg).norm (.of_forall fun x => ?_)
  simp [← mul_sub,phase,Complex.norm_exp]

theorem uniform_hat (hi : ∀ n, Integrable (u n)) (hc : ∀ n, Continuous (u n))
    (hv : Continuous v) (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hb : ∀ n x, ‖u n x‖ ≤ 2) (hm : MassTight u) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w, dist (𝓕 (u n) w) (𝓕 v w) < ε := by
  obtain ⟨hvi,ht'⟩ := tight_L1 hi hc hv ht hb hm
  filter_upwards [ht'.eventually (gt_mem_nhds hε)] with n hn
  exact fun w => (fourier_distance_bound (hi n) hvi w).trans_lt hn

#print axioms tight_L1
#print axioms fourier_distance_bound
#print axioms uniform_hat
end Sharpness.Packing
