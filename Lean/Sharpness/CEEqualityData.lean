import Sharpness.CEOptimal
import Sharpness.CECovering

/-! A simultaneous normalized equality witness with an unbounded open
positive spectrum. No periodicity, stationarity or smooth optimizer is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology FourierTransform
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

theorem IntegrableOptimizer.inversion (h : IntegrableOptimizer r f) : 𝓕 (𝓕 f) = f := by
  funext x
  have heq := congrFun (h.cont.fourierInv_fourier_eq h.int h.intHat) (-x)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,radial_even h.radial] at heq
  exact heq

theorem IntegrableOptimizer.unbounded (h : IntegrableOptimizer r f)
    (hd : 2 ≤ d) (hr : 0 < r) (hl : LP d r = 1) (he : density d r = 1)
    {B : ℝ} (hB : 0 < B) :
    ∃ x : Space d, B < ‖x‖ ∧ 0 < (𝓕 f x).re := by
  by_contra! hno
  have hb (x : Space d) (hx : B < ‖x‖) : 𝓕 f x = 0 :=
    Complex.ext (le_antisymm (hno x hx) (h.nonneg x)) (h.realHat x)
  let e := EuclideanSpace.basisFun (Fin d) ℝ ⟨0,by omega⟩
  have he' : ‖e‖ = 1 := by simp [e]
  obtain ⟨F,hF,hg,hm⟩ := entire_line_bound (𝓕 f) h.intHat e he' hB hb
  rw [h.inversion] at hg
  have hC : 0 < ∫ x, ‖𝓕 f x‖ := by
    have hh := Real.norm_fourier_le_integral_norm (𝓕 f) 0
    rw [h.inversion,h.origin,norm_one] at hh
    exact one_pos.trans_le hh
  have hz : F 0 = 0 := by
    refine persistent_exponential hd hr hl he hF hC (by positivity) hm ?_
    intro x hx hp
    rw [hg,show f (‖x‖ • e) = f x from h.radial (by simp [norm_smul,he'])]
    exact h.zeros x hx hp
  have h₀ := hg 0
  rw [Complex.ofReal_zero,zero_smul,h.origin,hz] at h₀
  exact zero_ne_one h₀

structure EqualityData (r : ℝ) (S : Set (Space d)) (f : Space d → ℂ) : Prop where
  packing : CoveringPacking r S
  optimizer : IntegrableOptimizer r f
  support : ∀ B : ℝ, 0 < B → ∃ w : Space d, B < ‖w‖ ∧ 0 < (𝓕 f w).re
  zeros : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f (x-y) = 0
  joint : Joint r S

theorem unit_data (hd : 2 ≤ d) (hr : 0 < r) (hl : LP d r = 1)
    (he : density d r = 1) :
    ∃ (S : Set (Space d)) (f : Space d → ℂ), EqualityData r S f := by
  have hd' : 0 < d := by omega
  obtain ⟨S,hs⟩ := covering_of_unit hd' hr hl he
  obtain ⟨f,hf⟩ := optimizer_exists hr hl
  refine ⟨S,f,hs,hf,fun _ hb => hf.unbounded hd hr hl he hb,?_,?_⟩
  · intro x hx y hy hne
    exact hf.zeros _ (by rw [← dist_eq_norm]; exact hs.sep hx hy hne) (hs.persist _ hx _ hy hne)
  · exact joint_of_upper hd' hr hs.sep (by rw [hs.dense,hl,ENNReal.ofReal_one])

theorem equality_iff_data (hd : 2 ≤ d) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔
      ∃ (S : Set (Space d)) (f : Space d → ℂ), EqualityData (unitRadius d) S f := by
  have hd' : 0 < d := by omega
  refine ⟨fun h => unit_data hd (unitRadius_pos d) (lp_unit d hd')
    ((sharp_iff_unit d hd' r hr).mp h),?_⟩
  rintro ⟨S,_,h⟩
  exact (equality_covering_iff hd' hr).mpr ⟨S,h.packing⟩

#print axioms IntegrableOptimizer.inversion
#print axioms IntegrableOptimizer.unbounded
#print axioms unit_data
#print axioms equality_iff_data
end Sharpness.Packing
