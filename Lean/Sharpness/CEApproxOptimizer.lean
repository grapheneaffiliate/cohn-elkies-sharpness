import Sharpness.CEOptimal
import Sharpness.CEUniformHat

/-! Normalized approximants whose Fourier transforms converge uniformly. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology SchwartzMap FourierTransform
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ}

def ApproxOptimizer (r : ℝ) (f : Space d → ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ g : 𝓢(Space d, ℂ), Feasible g r ∧
    (𝓕 g 0).re = 1 ∧ (g 0).re < 1+η ∧ ∀ w, dist (𝓕 g w) (𝓕 f w) < η

theorem optimizer_approximable (hr : 0 < r) (hl : LP d r = 1) :
    ∃ f : Space d → ℂ, IntegrableOptimizer r f ∧ ApproxOptimizer r f := by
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
  intro η hη
  have hpt (x : Space d) : Tendsto (fun n => u (φ n) x) atTop (𝓝 (f x)) :=
    hconv.tendsto_comp hf'.continuousAt tendsto_const_nhds
  have hh := uniform_hat (u:=fun n => (u (φ n) : Space d → ℂ))
    (fun n => (u (φ n)).integrable) (fun n => (u (φ n)).continuous) hf' hpt
    (fun n x => (finite_linf (hf (φ n)) x).trans (hb _)) htail η hη
  obtain ⟨n,hw,hc'⟩ := (hh.and (hφ.tendsto_atTop.eventually (hlim η hη))).exists
  refine ⟨u (φ n),hf _,hn _,hc',?_⟩
  simp only [SchwartzMap.fourier_coe]
  exact hw

#print axioms optimizer_approximable
end Sharpness.Packing
