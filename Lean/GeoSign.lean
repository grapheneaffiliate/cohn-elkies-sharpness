import GeoSteep

/-! From the annular estimate to a simple zero and a contact gap. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

variable {u : ℝ → ℝ} {m c : ℝ}

theorem value_zero (hr : 0 < r) (hf : ContinuousAt u r) (hv : u r ≤ 0) (hc : 0 < c)
    (h : ∀ q : ℝ, r/2 ≤ q → q < r → ∃ s : ℝ, q ≤ s ∧ s < r ∧ c * (r-q) < u s) :
    u r = 0 := by
  apply le_antisymm hv
  by_contra! he
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hf (gt_mem_nhds he))
  let q := max (r/2) (r-δ/2)
  have hl : q < r := max_lt (half_lt_self hr) (by linarith)
  obtain ⟨s,hs,hsr,hp⟩ := h q (le_max_left _ _) hl
  have hh : r-δ/2 ≤ s := (le_max_right _ _).trans hs
  have hu : u s < 0 := hb (show s ∈ ball r δ by
    rw [mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith)
  exact hu.not_ge (le_trans (mul_nonneg hc.le (sub_nonneg.mpr hl.le)) hp.le)

theorem neg_deriv (hr : 0 < r) (hf : HasDerivAt u m r) (hz : u r = 0) (hc : 0 < c)
    (h : ∀ q : ℝ, r/2 ≤ q → q < r → ∃ s : ℝ, q ≤ s ∧ s < r ∧ c * (r-q) < u s) :
    m ≤ -c := by
  by_contra! hm
  have ht := hasDerivAt_iff_tendsto_slope.mp hf
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp (ht (lt_mem_nhds hm))
  let q := max (r/2) (r-δ/2)
  have hl : q < r := max_lt (half_lt_self hr) (by linarith)
  obtain ⟨s,hs,hsr,hp⟩ := h q (le_max_left _ _) hl
  have hh : r-δ/2 ≤ s := (le_max_right _ _).trans hs
  have hu : -c < _root_.slope u r s := hb ⟨(show s ∈ ball r δ by
    rw [mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith),hsr.ne⟩
  rw [slope_def_field,hz,sub_zero,lt_div_iff_of_neg (sub_neg.mpr hsr)] at hu
  linarith only [hu,hp,mul_le_mul_of_nonneg_left hs hc.le]

theorem negative_interval (hf : HasDerivAt u m r) (hz : u r = 0) (hm : m < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, r < s → s < r+δ → u s < 0 := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hf
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp (ht (gt_mem_nhds hm))
  refine ⟨δ,hδ,?_⟩
  intro s hs hl
  have hu : _root_.slope u r s < 0 := hb ⟨(show s ∈ ball r δ by
    rw [mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith),hs.ne'⟩
  rwa [slope_def_field,hz,sub_zero,div_lt_iff₀ (sub_pos.mpr hs),zero_mul] at hu

#print axioms value_zero
#print axioms neg_deriv
#print axioms negative_interval
end Sharpness.Packing.Angular
