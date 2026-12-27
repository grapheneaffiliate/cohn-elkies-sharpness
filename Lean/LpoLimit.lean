import LpoSmoothed

/-! The restriction to Schwartz tests has no cost for radial compactly supported tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

theorem compact_radial (hr : 0 < r) (hf : Test r f) (ho : Outside R f) (ha : IsRadial f) :
    LP d r * (𝓕 f 0).re ≤ (f 0).re := by
  by_contra! hh
  obtain ⟨a,ha₀,ha₁⟩ := exists_between hh
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    ((hf.cont.re.continuousAt (x:=0)).eventually (gt_mem_nhds ha₀))
  have hlim : Tendsto (fun t : ℝ => (r/(r+t))^d * LP d r * (𝓕 f 0).re)
      (𝓝[>] 0) (𝓝 (LP d r * (𝓕 f 0).re)) := by
    have hc : ContinuousAt (fun t : ℝ => (r/(r+t))^d * LP d r * (𝓕 f 0).re) 0 := by
      fun_prop (disch := simp [hr.ne'])
    simpa only [add_zero,div_self hr.ne',one_pow,one_mul] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  refine (not_le.mpr ha₁) (le_of_tendsto hlim ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with t ht ht'
  have ht₀ : 0 < t := ht
  rw [← lp_scale d r (r+t) hr (by linarith)]
  apply smoothed_bound hf ho ha ht₀ a
  intro y hy
  have hyy : dist (-y) 0 < δ := by
    rw [dist_zero_right,norm_neg]
    exact hy.trans ht'
  exact (hb hyy).le

#print axioms compact_radial

end Sharpness.Packing.Extension
