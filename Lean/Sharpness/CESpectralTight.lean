import Sharpness.CESmoothing

/-! A uniform Fourier tail bound for normalized near-minimizers, with no
hypothesis that the infimum is attained. -/
set_option autoImplicit false
open Metric Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ}

private theorem highMass_le_difference {s B : ℝ} {f g : 𝓢(Space d, ℂ)}
    (hf : Feasible f r) (hg : Feasible g s)
    (hfg : ∀ x, ‖𝓕 g x‖ ≤ ‖𝓕 f x‖)
    (hout : ∀ x, B < ‖x‖ → 2 * ‖𝓕 g x‖ ≤ ‖𝓕 f x‖) :
    highMass f B ≤ 2 * ((f 0).re - (g 0).re) := by
  let S := (closedBall (0 : Space d) B)ᶜ
  have hS : MeasurableSet S := measurableSet_closedBall.compl
  have hi := (𝓕 f).integrable.norm (μ := (volume : Measure (Space d)))
  have hj := (𝓕 g).integrable.norm (μ := (volume : Measure (Space d)))
  have hle : (∫ x, S.indicator (fun y => ‖𝓕 f y‖) x) ≤
      ∫ x, 2 * (‖𝓕 f x‖ - ‖𝓕 g x‖) := by
    refine integral_mono (hi.indicator hS) ((hi.sub hj).const_mul 2) ?_
    intro x
    change S.indicator (fun y => ‖𝓕 f y‖) x ≤ 2 * (‖𝓕 f x‖ - ‖𝓕 g x‖)
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hx' : B < ‖x‖ := by simpa [S,mem_closedBall] using hx
      linarith only [hout x hx']
    rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hfg x))
  rw [integral_indicator hS,integral_const_mul,integral_sub hi hj,
    spectral_mass hf,spectral_mass hg] at hle
  exact hle

/-- The cutoff is independent of the separation and the competitor.
Only the smoothing radius and the dimension enter its construction. -/
theorem spectral_deficit {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ {r : ℝ}, 0 < r → ∀ f : 𝓢(Space d, ℂ), Feasible f r →
      (𝓕 f 0).re = 1 → highMass f B ≤ 2 * ((f 0).re - (r/(r+t))^d * LP d r) := by
  obtain ⟨B,hB,hs⟩ := smoothing (d := d) ht
  refine ⟨B,hB,?_⟩
  intro r hr f hf hn
  obtain ⟨g,hg,hn',hfg,hout⟩ := hs hf
  have hcost : LP d (r+t) ≤ cost g := csInf_le (ratios_bdd _ _) ⟨g,hg,rfl⟩
  rw [lp_scale d r (r+t) hr (by positivity),cost,hn',hn,div_one] at hcost
  exact (highMass_le_difference hf hg hfg hout).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hcost _) (by norm_num))

theorem spectral_tight (hr : 0 < r) (hl : LP d r = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : 𝓢(Space d, ℂ), Feasible f r →
      (𝓕 f 0).re = 1 → (f 0).re < 1+ε/4 → highMass f B ≤ ε := by
  have htend : Tendsto (fun t : ℝ => (r/(r+t))^d) (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt (fun t : ℝ => (r/(r+t))^d) 0 := by
      fun_prop (disch := positivity)
    simpa [hr.ne'] using (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 1-ε/4 < (r/(r+t))^d := by
    filter_upwards [self_mem_nhdsWithin,htend.eventually
      (lt_mem_nhds (by linarith : 1-ε/4 < 1))] with t ht hu
    exact ⟨ht,hu⟩
  obtain ⟨t,ht,hu⟩ := hev.exists
  obtain ⟨B,hB,h⟩ := spectral_deficit (d := d) ht
  refine ⟨B,hB,fun f hf hn hc => (h hr f hf hn).trans ?_⟩
  rw [hl,mul_one]
  linarith only [hu,hc]

#print axioms spectral_deficit
#print axioms spectral_tight
end Sharpness.Packing
