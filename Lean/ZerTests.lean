import ZerEight
import ZerTwentyFour
import RgdLawScale
import EightAndTwentyFour

/-! The two concrete sharp functions have the extra physical zeros property needed for rigidity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


open MagicBridge

open MagicFunction.g.CohnElkies in
theorem strict_eight : StrictTest (unitRadius 8) _root_.g := by
    have ht := exact_of_magic (d := 8) _root_.g gRadial g_apply_eq_gRadial_norm_sq
      g_real g_real_fourier _root_.g_zero _root_.fourier_g_zero
      (by rw [radius_eight];exact g_cohnElkies₁) g_cohnElkies₂
    rw [← radius_unit (Or.inl (rfl : 8 = 8))]
    refine ⟨ht.1,by rw [_root_.g_zero,Complex.one_re],ht.2,?_⟩
    rw [radius_eight]
    exact Strict.eight_zero

open SpherePacking.Dim24 in
theorem strict_leech : StrictTest (unitRadius 24) SpherePacking.Dim24.f := by
  have ht := exact_of_magic (d := 24) SpherePacking.Dim24.f
    (fun u => (-(Real.pi * Complex.I) / (113218560 : ℂ)) * aProfile u -
      (Complex.I / ((262080 : ℂ) * Real.pi)) * bProfile u)
    LaplaceTmp.LaplaceApply.f_apply f_real f_real_fourier f_zero fourier_f_zero
    (by rw [radius_twenty_four];exact f_cohnElkies₁) f_cohnElkies₂
  rw [← radius_unit (Or.inr (rfl : 24 = 24))]
  refine ⟨ht.1,by rw [f_zero,Complex.one_re],ht.2,?_⟩
  rw [radius_twenty_four]
  exact Strict.leech_zero

theorem strict_exists (h : d = 8 ∨ d = 24) : ∃ f : 𝓢(Space d, ℂ), StrictTest (unitRadius d) f := by
  rcases h with rfl|rfl
  · exact ⟨_,strict_eight⟩
  · exact ⟨_,strict_leech⟩

theorem Repeats.conclusion (hd : 3 ≤ d) (hr : 0 < r) (hs : Separated r S) (hp : Repeats S)
    (hu : upper S = ENNReal.ofReal (LP d r)) :
    (d = 8 ∨ d = 24) ∧ UnitCoset (unitRadius d) ((unitRadius d/r) • S) := by
  have h := (eight_and_twenty_four d hd r hr).mp (Repeats.sharp (by omega) hr hs hu)
  obtain ⟨_,hf⟩ := strict_exists h
  exact ⟨h,hp.normalized_coset (by omega) hr hf hs hu⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}
variable [IsProbabilityMeasure μ]

theorem Supported.conclusion (hd : 3 ≤ d) (hr : 0 < r)
    (ha : Stationary μ A r (LP d r)) (hs : Supported μ A r S) :
    (d = 8 ∨ d = 24) ∧ UnitCoset (unitRadius d) ((unitRadius d/r) • S) := by
  have h := (eight_and_twenty_four d hd r hr).mp (ha.sharp (by omega) hr)
  obtain ⟨_,hf⟩ := strict_exists h
  exact ⟨h,hs.normalized_coset (by omega) hr hf ha⟩


#print axioms strict_eight
#print axioms strict_leech
#print axioms strict_exists
#print axioms Repeats.conclusion
#print axioms Supported.conclusion
end Sharpness.Packing.Rigidity
