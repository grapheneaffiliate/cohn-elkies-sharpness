import EightAndTwentyFour

/-!
# Definition audit

Restate both extrema using the ordinary Mathlib notions only. In
particular the supremum ranges over arbitrary subsets of Euclidean
space and the Fourier test has no prescribed zeros.
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Audit

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def packingValue (d : ℕ) (r : ℝ) : ENNReal :=
  ⨆ S : Set (E d), ⨆ _ : S.Pairwise (fun x y => r ≤ dist x y),
    limsup (fun T : ℝ => (↑(S ∩ Metric.ball 0 T).encard : ENNReal) /
      volume (Metric.ball (0 : E d) T)) atTop

def fourierValue (d : ℕ) (r : ℝ) : ℝ :=
  sInf {w : ℝ | ∃ f : 𝓢(E d, ℂ),
    (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧
    (∀ x, (f x).im = 0) ∧
    (∀ ξ, (𝓕 f ξ).im = 0) ∧
    0 < (𝓕 f 0).re ∧
    (∀ ξ, 0 ≤ (𝓕 f ξ).re) ∧
    (∀ x, r ≤ ‖x‖ → (f x).re ≤ 0) ∧
    w = (f 0).re / (𝓕 f 0).re}

theorem packing_eq (d : ℕ) (r : ℝ) : packingValue d r = density d r := rfl

theorem fourier_eq (d : ℕ) (r : ℝ) : fourierValue d r = LP d r := by
  unfold fourierValue LP
  congr 1
  ext w
  constructor
  · rintro ⟨f,hrad,hre,hhat,hp,hn,ht,hw⟩
    exact ⟨f,⟨fun {x y} h => hrad x y h,hre,hhat,hp,hn,ht⟩,hw⟩
  rintro ⟨f,hf,hw⟩
  exact ⟨f,fun _ _ h => hf.radial h,hf.real,hf.realHat,hf.pos,hf.nonneg,hf.tail,hw⟩

theorem full_statement (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    packingValue d r ≤ ENNReal.ofReal (fourierValue d r) ∧
    (packingValue d r = ENNReal.ofReal (fourierValue d r) ↔ d = 8 ∨ d = 24) := by
  rw [packing_eq,fourier_eq]
  exact classification d hd r hr

#print axioms packing_eq
#print axioms fourier_eq
#print axioms full_statement
end Sharpness.Packing.Audit
