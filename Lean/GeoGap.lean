import GeoSign
import GeoDiff

/-! Equality forces a contact gap for every jointly approximated optimizer. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

theorem value (hf : Function.IsRadial f) (i : Fin d) (x : Space d) :
    profile f (frame d i) ‖x‖ = (f x).re := by
  unfold profile
  exact congrArg Complex.re (hf (by simp [norm_smul]))

theorem smooth_pos (hd : 5 ≤ d) (hf : IntegrableOptimizer r f) (i : Fin d)
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ (profile f (frame d i)) t := by
  have h : Function.IsRadial (𝓕 (𝓕 f)) := by rw [hf.inversion]; exact hf.radial
  have hx := (dprofile hd hf.contHat hf.intHat hf.realHat h i ht).differentiableAt
  rwa [hf.inversion] at hx

structure SimpleContact (r : ℝ) (f : Space d → ℂ) : Prop where
  zero : ∀ x : Space d, ‖x‖ = r → f x = 0
  inward : ∀ i : Fin d, ∃ m : ℝ, m < 0 ∧ HasDerivAt (profile f (frame d i)) m r
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ x : Space d, r < ‖x‖ → ‖x‖ < r+δ → (f x).re < 0

theorem radial_steep (hd : 5 ≤ d) (hr : 0 < r) (he : density d r = 1)
    (hf : IntegrableOptimizer r f) (ha : DualApprox r f) (i : Fin d) :
    profile f (frame d i) r = 0 ∧
      ∃ m : ℝ, m < 0 ∧ HasDerivAt (profile f (frame d i)) m r := by
  have hdiff := (smooth_pos hd hf i hr).hasDerivAt
  obtain ⟨c,hc,h⟩ := annulus (by omega) hr he ha
  have hh (q : ℝ) (hq : r/2 ≤ q) (hqr : q < r) :
      ∃ t, q ≤ t ∧ t < r ∧ c * (r-q) < profile f (frame d i) t := by
    obtain ⟨x,hx,hxr,hfx⟩ := h q hq hqr
    exact ⟨‖x‖,hx,hxr,by rwa [value hf.radial]⟩
  have hle : profile f (frame d i) r ≤ 0 := by
    apply hf.tail
    rw [norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  have hz := value_zero hr hdiff.continuousAt hle hc hh
  exact ⟨hz,_,lt_of_le_of_lt (neg_deriv hr hdiff hz hc hh) (neg_neg_of_pos hc),hdiff⟩

theorem simple (hd : 5 ≤ d) (hr : 0 < r) (he : density d r = 1)
    (hf : IntegrableOptimizer r f) (ha : DualApprox r f) : SimpleContact r f := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨hz,m,hm,hdiff⟩ := radial_steep hd hr he hf ha i
  refine ⟨?_,fun j => (radial_steep hd hr he hf ha j).2,?_⟩
  · intro x hx
    exact Complex.ext (by rw [← value hf.radial i,hx,hz,Complex.zero_re]) (hf.real x)
  · obtain ⟨δ,hδ,h⟩ := negative_interval hdiff hz hm
    refine ⟨δ,hδ,fun x hx hu => ?_⟩
    rw [← value hf.radial i]
    exact h _ hx hu

theorem separate (h : SimpleContact r f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Space d, r ≤ ‖x‖ → f x = 0 → ‖x‖ = r ∨ r+δ ≤ ‖x‖ := by
  obtain ⟨δ,hδ,hn⟩ := h.gap
  refine ⟨δ,hδ,?_⟩
  intro x hx hz
  by_cases he : ‖x‖ = r
  · exact Or.inl he
  right
  by_contra! hl
  have ht := hn x (lt_of_le_of_ne hx (Ne.symm he)) hl
  rw [hz,Complex.zero_re] at ht
  exact lt_irrefl _ ht

#print axioms smooth_pos
#print axioms radial_steep
#print axioms simple
#print axioms separate
end Sharpness.Packing.Angular
