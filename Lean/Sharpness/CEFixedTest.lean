import Sharpness.CETight

/-! Dense windows for a prescribed near-optimal Schwartz test in the
normalization where the density and LP value both equal one. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Metric
open scoped FourierTransform SchwartzMap
namespace Sharpness.Packing
open HalfMass

theorem fixed_test_windows {d : ℕ} {r δ : ℝ} {f : 𝓢(Space d, ℂ)}
    (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (h : density d r = 1)
    (hδ : 0 < δ) (hu : δ ≤ 1/20) (hf : Feasible f r) (hcost : cost f < 1 + δ^2/5) :
    ∀ T : ℝ, ∃ R : ℝ, ∃ s : Finset (Space d), T < R ∧
      Separated r (s : Set (Space d)) ∧ (∀ x ∈ s, x ∈ ball (0 : Space d) R) ∧
      (1-δ)^2 * vol d (R+r) < s.card ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖f (x-y)‖ ≤ δ*(f 0).re) := by
  intro T
  have he : density d r = ENNReal.ofReal (LP d r) := by rw [hl, h, ENNReal.ofReal_one]
  have hη : 0 < δ^2/5 := by positivity
  have hm : δ^2/5 ≤ 1/4 := by nlinarith
  have hcost' : cost f < (1+δ^2/5)*LP d r := by rwa [hl, mul_one]
  obtain ⟨U,hU⟩ := eventually_atTop.1
    (window_estimate hd hf (positive_energy hf) (δ^2/5) hη)
  obtain ⟨R,s,hR,hsep,hb,hc⟩ :=
    equality_windows d r hr he (δ^2/5) hη (by linarith) (max T U)
  obtain ⟨ht,hu'⟩ := max_lt_iff.mp hR
  have hdef := loss_algebra hη hm ENNReal.toReal_nonneg (lp_pos d hr) hf.first_pos
    hcost' hc (hU R hu'.le s hb)
  have hsmall' : defect f s < δ^2*s.card*(f 0).re := by linarith only [hdef]
  obtain ⟨t,hts,hn,hsmall⟩ := prune hf hsep hδ hsmall'
  refine ⟨R,t,ht,(fun _ hx _ hy ne => hsep (hts hx) (hts hy) ne),
    fun x hx => hb x (hts hx),?_,?_⟩
  · rw [hl, mul_one] at hc
    have hv : 0 ≤ vol d (R+r) := ENNReal.toReal_nonneg
    have hδ' : 1-δ ≤ 1-δ^2/5 := by nlinarith
    have hz : 0 < 1-δ := by linarith
    calc
      _ = (1-δ)*((1-δ)*vol d (R+r)) := by ring
      _ ≤ (1-δ)*((1-δ^2/5)*vol d (R+r)) := by gcongr
      _ < (1-δ)*(s.card:ℝ) := mul_lt_mul_of_pos_left hc hz
      _ < _ := hn
  · intro x hx y hy ne
    have hy' := (Finset.single_le_sum (f := fun y => loss f x y)
      (fun z hz => loss_nonneg hf hsep x z (hts hx) (hts hz)) hy).trans (hsmall x hx)
    rw [loss, ite_eq_right ne] at hy'
    have hreal : (((f (x-y)).re : ℝ) : ℂ) = f (x-y) := by
      simpa [hf.real] using Complex.re_add_im (f (x-y))
    rw [← hreal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (hf.tail _ (by rw [← dist_eq_norm_sub]; exact hsep (hts hx) (hts hy) ne))]
    exact hy'

#print axioms fixed_test_windows

end Sharpness.Packing
