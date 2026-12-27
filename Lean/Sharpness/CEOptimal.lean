import Sharpness.CEOptimizer
import Sharpness.CEPhysicalTail
import Sharpness.CESpectralTight
import Sharpness.CEEquicont

/-! The normalized infimum has a continuous, integrable optimizer with
integrable Fourier transform and every persistent difference as a zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology SchwartzMap FourierTransform
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ}

theorem optimizer_exists (hr : 0 < r) (hl : LP d r = 1) :
    ∃ f : Space d → ℂ, IntegrableOptimizer r f := by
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
  refine ⟨f,optimizer_limit (u:=u ∘ φ) hl (fun n => hf (φ n)) (fun n => hn (φ n))
    (fun n => hb (φ n)) (fun η hη => hφ.tendsto_atTop.eventually (hlim η hη)) ?_ hf' hr' hconv⟩
  intro η hη
  obtain ⟨B,hB,δ,hδ,h⟩ := physical_tail hr hl hη
  exact ⟨B,hB,hφ.tendsto_atTop.eventually ((hlim δ hδ).mono fun n hi =>
    h (u n) (hf n) (hn n) hi)⟩

theorem unit_optimizer (hd : 0 < d) :
    ∃ f : Space d → ℂ, IntegrableOptimizer (unitRadius d) f :=
  optimizer_exists (unitRadius_pos d) (lp_unit d hd)

theorem eight_optimizer :
    ∃ f : Space 8 → ℂ, IntegrableOptimizer (unitRadius 8) f := unit_optimizer (by decide)

theorem reject_origin {f : Space d → ℂ} (h : IntegrableOptimizer r f) : f 0 ≠ 0 := by
  rw [h.origin]
  exact one_ne_zero

#print axioms optimizer_exists
#print axioms unit_optimizer
#print axioms eight_optimizer
#print axioms reject_origin
end Sharpness.Packing
