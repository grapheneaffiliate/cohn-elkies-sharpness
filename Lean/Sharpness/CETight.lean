import Sharpness.CEProof
import Sharpness.CESmallLoss

/-! Near equality on every retained center, without assuming attainment. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Metric
open scoped FourierTransform SchwartzMap
namespace Sharpness.Packing
open HalfMass

def Tight (d : ℕ) (r : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ f : 𝓢(Space d, ℂ), Feasible f r ∧ cost f < (1+δ^2/5)*LP d r ∧
    ∀ T : ℝ, ∃ R : ℝ, ∃ s : Finset (Space d), T < R ∧
      Separated r (s : Set (Space d)) ∧ (∀ x ∈ s, x ∈ ball (0 : Space d) R) ∧
      (1-δ)^2*LP d r*vol d (R+r) < s.card ∧
      (∀ x ∈ s, ∑ y ∈ s, loss f x y ≤ δ*(f 0).re) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖f (x-y)‖ ≤ δ*(f 0).re)

theorem equality_tight {d : ℕ} {r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (h : density d r = ENNReal.ofReal (LP d r)) : Tight d r := by
  intro δ hδ hu
  have hm : δ^2/5 ≤ 1/4 := by nlinarith
  obtain ⟨f,hf,hs,hw⟩ := few_losses hd hr h (fun _ he => positive_energy he)
    (by positivity) hm
  refine ⟨f,hf,hs,?_⟩
  intro T
  obtain ⟨R,s,ht,hsep,hb,hc,hdef⟩ := hw T
  have hl : defect f s < δ^2*s.card*(f 0).re := by linarith only [hdef]
  obtain ⟨t,hts,hn,hsmall⟩ := prune hf hsep hδ hl
  refine ⟨R,t,ht,(fun _ hx _ hy ne => hsep (hts hx) (hts hy) ne),
    fun x hx => hb x (hts hx),?_,hsmall,?_⟩

  · have hp := lp_pos d hr
    have hv : 0 ≤ vol d (R+r) := ENNReal.toReal_nonneg
    have hδ' : 1-δ ≤ 1-δ^2/5 := by nlinarith
    have hz : 0 < 1-δ := by linarith
    calc
      _ = (1-δ)*((1-δ)*LP d r*vol d (R+r)) := by ring
      _ ≤ (1-δ)*((1-δ^2/5)*LP d r*vol d (R+r)) := by gcongr
      _ < (1-δ)*(s.card:ℝ) := by gcongr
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

#print axioms equality_tight

end Sharpness.Packing
