import Sharpness.CEApproxOptimizer

/-! Joint approximation on the full Fourier side and on bounded physical regions. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology SchwartzMap FourierTransform
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ}

def DualApprox (r : ℝ) (f : Space d → ℂ) : Prop :=
  ∀ η L : ℝ, 0 < η → ∃ g : 𝓢(Space d, ℂ), Feasible g r ∧
    (𝓕 g 0).re = 1 ∧ (g 0).re < 1+η ∧
    (∀ w, dist (𝓕 g w) (𝓕 f w) ≤ η) ∧
    (∀ x, ‖x‖ ≤ L → dist (g x) (f x) ≤ η)

theorem DualApprox.approx {f : Space d → ℂ} (h : DualApprox r f) :
    ApproxOptimizer r f := by
  intro η hη
  obtain ⟨g,hg,hn,hc,hw,_⟩ := h (η/2) 0 (half_pos hη)
  exact ⟨g,hg,hn,hc.trans (by linarith),fun w => (hw w).trans_lt (half_lt_self hη)⟩

theorem dual_approx (hr : 0 < r) (hl : LP d r = 1) :
    ∃ f : Space d → ℂ, IntegrableOptimizer r f ∧ DualApprox r f := by
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hf hn hc using fun n => normalized_near hr hl (by unfold ε; positivity : 0 < ε n)
  have hb (n : ℕ) : (u n 0).re ≤ 2 := by
    have hu : ε n ≤ 1 := div_le_self zero_le_one (by simp)
    linarith [hc n]
  have hlim (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, (u n 0).re < 1+δ := by
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n h
    exact (hc n).trans (by linarith)
  have hm : ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, highMass (u n) B ≤ η := by
    intro η hη
    obtain ⟨B,hB,h⟩ := spectral_tight hr hl hη
    exact ⟨B,hB,(hlim (η/4) (by positivity)).mono fun n h' => h (u n) (hf n) (hn n) h'⟩
  obtain ⟨f,hf',hr',_,φ,hφ,hconv⟩ := physical_limit (f:=u)
    (fun n => (spectral_mass (hf n)).trans_le (hb n)) (fun n => (hf n).radial) hm
  have htail : MassTight (fun n => (u (φ n) : Space d → ℂ)) := by
    intro η hη
    obtain ⟨B,hB,δ,hδ,h⟩ := physical_tail hr hl hη
    exact ⟨B,hB,hφ.tendsto_atTop.eventually ((hlim δ hδ).mono fun n hi =>
      h (u n) (hf n) (hn n) hi)⟩
  refine ⟨f,optimizer_limit (u:=u ∘ φ) hl (fun n => hf (φ n)) (fun n => hn (φ n))
    (fun n => hb (φ n)) (fun η hη => hφ.tendsto_atTop.eventually (hlim η hη))
    htail hf' hr' hconv,?_⟩
  intro η L hη
  have hpt (x : Space d) : Tendsto (fun n => u (φ n) x) atTop (𝓝 (f x)) :=
    hconv.tendsto_comp hf'.continuousAt tendsto_const_nhds
  have hh := uniform_hat (u:=fun n => (u (φ n) : Space d → ℂ))
    (fun n => (u (φ n)).integrable) (fun n => (u (φ n)).continuous) hf' hpt
    (fun n x => (finite_linf (hf (φ n)) x).trans (hb _)) htail η hη
  have hball := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : Space d) L)).mp hconv.tendstoLocallyUniformlyOn
  obtain ⟨n,hw,hc',hx⟩ := (hh.and ((hφ.tendsto_atTop.eventually (hlim η hη)).and
    (Metric.tendstoUniformlyOn_iff.mp hball η hη))).exists
  refine ⟨u (φ n),hf _,hn _,hc',?_,?_⟩
  · simp only [SchwartzMap.fourier_coe]
    exact fun w => (hw w).le
  intro x hx'
  rw [dist_comm]
  exact (hx x (mem_closedBall.mpr (by rwa [dist_zero_right]))).le

#print axioms DualApprox.approx
#print axioms dual_approx
end Sharpness.Packing
