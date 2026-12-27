import Sharpness.CECompactTests

/-! What passes to a continuous integrable optimizer.
The limit need not be Schwartz. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology SchwartzMap FourierTransform
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ}

structure IntegrableOptimizer (r : ℝ) (f : Space d → ℂ) : Prop where
  cont : Continuous f
  int : Integrable f
  contHat : Continuous (𝓕 f)
  intHat : Integrable (𝓕 f)
  radial : Function.IsRadial f
  real : ∀ x, (f x).im = 0
  realHat : ∀ x, (𝓕 f x).im = 0
  origin : f 0 = 1
  originHat : 𝓕 f 0 = 1
  nonneg : ∀ x, 0 ≤ (𝓕 f x).re
  tail : ∀ x, r ≤ ‖x‖ → (f x).re ≤ 0
  zeros : ∀ x, r ≤ ‖x‖ → Persistent r x → f x = 0

theorem finite_linf {f : 𝓢(Space d, ℂ)} (hf : Feasible f r) (x : Space d) :
    ‖f x‖ ≤ (f 0).re := by
  let g : 𝓢(Space d, ℂ) := 𝓕 f
  have h := Real.norm_fourier_le_integral_norm (g : Space d → ℂ) x
  unfold g at h
  rwa [← SchwartzMap.fourier_coe, fourier_square hf.radial,spectral_mass hf] at h

theorem optimizer_limit {u : ℕ → 𝓢(Space d, ℂ)} {v : Space d → ℂ}
    (hl : LP d r = 1) (hf : ∀ n, Feasible (u n) r)
    (hn : ∀ n, (𝓕 (u n) 0).re = 1)
    (hb : ∀ n, (u n 0).re ≤ 2)
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (u n 0).re < 1+η)
    (hm : MassTight (fun n => (u n : Space d → ℂ)))
    (hv : Continuous v) (hr : Function.IsRadial v)
    (hu : TendstoLocallyUniformly (fun n => (u n : Space d → ℂ)) v atTop) :
    IntegrableOptimizer r v := by
  have ht (x : Space d) : Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
    hu.tendsto_comp hv.continuousAt tendsto_const_nhds
  have hb' (n : ℕ) (x : Space d) : ‖u n x‖ ≤ 2 :=
    (finite_linf (hf n) x).trans (hb n)
  have hv' := (tight_limit (fun n => (u n).integrable) (fun n => (u n).continuous)
    hv ht hb' hm).1
  have hhat : Continuous (𝓕 v) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hv'
  have hh (w : Space d) : Tendsto (fun n => 𝓕 (u n) w) atTop (𝓝 (𝓕 v w)) := by
    have h := tight_fourier (u:=fun n => (u n : Space d → ℂ)) (fun n => (u n).integrable) (fun n => (u n).continuous)
      hv ht hb' hm w
    simp only [SchwartzMap.fourier_coe]
    exact h
  have hi := (mass_limit (d:=d) (μ:=volume) (v:=𝓕 v) (u:=fun n x => 𝓕 (u n) x) (by norm_num : (0:ℝ) ≤ 2)
    (fun n => (𝓕 (u n)).integrable) (fun n => (𝓕 (u n)).continuous) hhat hh
    (.of_forall fun n => (spectral_mass (hf n)).trans_le (hb n))).1
  have hre (x : Space d) : (v x).im = 0 :=
    tendsto_nhds_unique ((ht x).im)
      (tendsto_const_nhds.congr' (.of_forall fun n => ((hf n).real x).symm))
  have him (x : Space d) : (𝓕 v x).im = 0 :=
    tendsto_nhds_unique ((hh x).im)
      (tendsto_const_nhds.congr' (.of_forall fun n => ((hf n).realHat x).symm))
  have htail (x : Space d) (hx : r ≤ ‖x‖) : (v x).re ≤ 0 :=
    le_of_tendsto ((ht x).re)
      (.of_forall fun n => (hf n).tail x hx)
  refine ⟨hv,hv',hhat,hi,hr,hre,him,?_,?_,?_,htail,?_⟩
  · refine Complex.ext ?_ (hre 0)
    have h₀ : Tendsto (fun n => (u n 0).re) atTop (𝓝 (v 0).re) := (ht 0).re
    change (v 0).re = 1
    refine le_antisymm ?_ (ge_of_tendsto h₀ (.of_forall fun n => ?_))
    · by_contra! h
      have he := le_of_tendsto h₀ ((hc ((v 0).re/2-1/2) (by linarith)).mono
        fun _ hx => hx.le)
      linarith
    · have hl' : LP d r ≤ cost (u n) := csInf_le (ratios_bdd _ _) ⟨u n,hf n,rfl⟩
      rwa [cost,hn,div_one,hl] at hl'
  · refine Complex.ext ?_ (him 0)
    change (𝓕 v 0).re = 1
    exact tendsto_nhds_unique ((hh 0).re)
      (tendsto_const_nhds.congr' (.of_forall fun n => (hn n).symm))
  · intro x
    exact ge_of_tendsto ((hh x).re)
      (.of_forall fun n => (hf n).nonneg x)
  intro x hx hp
  refine Complex.ext (le_antisymm (htail x hx) ?_) (hre x)
  change 0 ≤ (v x).re
  by_contra! h
  let b := -(v x).re/3
  have hpos : 0 < b := by unfold b; linarith
  obtain ⟨T,hT,hall⟩ := Metric.tendstoLocallyUniformly_iff.mp hu b hpos x
  obtain ⟨U,hU,hopen,hxU⟩ := _root_.mem_nhds_iff.mp (inter_mem hT
    (hv.re.continuousAt (x:=x) (gt_mem_nhds (show (v x).re < -2*b by unfold b;linarith))))
  apply hp U hopen hxU
  refine ⟨b,hpos,?_⟩
  intro η hη
  obtain ⟨n,h₁,h₂⟩ := (hall.and (hc η hη)).exists
  refine ⟨u n,hf n,hn n,h₂,?_⟩
  intro y hy _
  have h₃ : (v y).re < -2*b := (hU hy).2
  have hd : dist (v y) (u n y) < b := h₁ y (hU hy).1
  rw [dist_comm,dist_eq_norm] at hd
  have h₄ := Complex.re_le_norm (u n y - v y)
  rw [Complex.sub_re] at h₄
  linarith

#print axioms finite_linf
#print axioms optimizer_limit
end Sharpness.Packing
