import GeoPress

/-! Every sufficiently thin annulus inside contact has a linearly large value. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

open scoped SchwartzMap
open HalfMass

theorem annulus (hd : 0 < d) (hr : 0 < r) (he : density d r = 1) (ha : DualApprox r f) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, r/2 ≤ q → q < r →
      ∃ x : Space d, q ≤ ‖x‖ ∧ ‖x‖ < r ∧ c * (r-q) < (f x).re := by
  obtain ⟨K,hK,hcap⟩ := window_cap (d:=d) (half_pos hr) r
  let c := 1/(4*r*(1+K))
  have hc : 0 < c := by unfold c;positivity
  refine ⟨c,hc,?_⟩
  intro q hq hl
  have hq' := (half_pos hr).trans_le hq
  have hδ := sub_pos.mpr hl
  let b := c * (r-q)
  have hb := mul_pos hc hδ
  by_contra! hn
  obtain ⟨g,hg,h0,h1,_,hnear⟩ := ha b r hb
  have htail (x : Space d) (h : q ≤ ‖x‖) (hh : ‖x‖ < r) : (g x).re ≤ b+b := by
    have hlt := hnear x hh.le
    rw [dist_eq_norm] at hlt
    have hle := (Complex.re_le_norm _).trans hlt
    rw [Complex.sub_re] at hle
    exact (sub_le_iff_le_add.mp hle).trans (add_le_add le_rfl (hn x h hh))
  have hA : 0 < 1 + (b+b) + K * (b+b) := by dsimp [b];positivity
  have h := CdLS.density_energy hd hr hg hA
    (compressed_finite hq (add_pos hb hb) hcap hg
      (h1.le.trans (add_le_add le_rfl (le_add_of_nonneg_left hb.le))) htail)
  rw [h0,div_one] at h
  have he' := (rescale_lower hd hr he hq' hl.le).trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top h)
  rw [ENNReal.toReal_ofReal hA.le] at he'
  have hcost : b+b+K*(b+b) = (r-q)/r/2 := by
    unfold b c
    field_simp
    ring
  linarith only [he',hcost,div_pos hδ hr]

#print axioms annulus
end Sharpness.Packing.Angular
