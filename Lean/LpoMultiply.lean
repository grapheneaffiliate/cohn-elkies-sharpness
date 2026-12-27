import LpoTame
import LpoFlip
import LpoCutoff

/-! Truncation by a nonnegative positive definite bump preserves the signs. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

theorem product_test (hf : Test r f) {u : 𝓢(Space d,ℂ)} (hu : Feasible u R)
    (hp : ∀ x, 0 ≤ (u x).re) (h0 : 0 < (𝓕 (fun x => f x * u x) 0).re) :
    Test r (fun x => f x * u x) := by
  have hc := hf.cont.mul u.continuous
  refine ⟨hc,hc.integrable_of_hasCompactSupport (product_outside hu hp f).compact,
    ?_,?_,h0,?_,?_⟩
  · intro x
    rw [Complex.mul_im,hu.real,hf.real,mul_zero,zero_mul,add_zero]
  · intro w
    rw [multiply_transform hf.int u hu.radial]
    apply im_mean
    intro v
    rw [Complex.mul_im,hu.realHat,hf.spectrum,mul_zero,zero_mul,add_zero]
  · intro w
    rw [multiply_transform hf.int u hu.radial]
    apply re_mean
    intro v
    rw [Complex.mul_re,hu.realHat,mul_zero,sub_zero]
    exact mul_nonneg (hf.nonneg _) (hu.nonneg _)
  intro x hx
  rw [Complex.mul_re,hu.real,mul_zero,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (hf.tail x hx) (hp x)

#print axioms product_test

end Sharpness.Packing.Extension
