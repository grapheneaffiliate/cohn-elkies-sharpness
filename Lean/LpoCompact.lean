import LpoTame
import LpoLimit

/-! Radialization of a compactly supported function preserves its ratio. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

theorem compact_test (hr : 0 < r) (hf : Test r f) (ho : Outside R f) :
    LP d r * (𝓕 f 0).re ≤ (f 0).re := by
  have h := compact_radial hr (mean_test hf ho) (ho.average (uniform d) act) (radial_mean f)
  rw [mean_transform (uniform d) act joint_act hf.cont ho,average_zero,average_zero] at h
  exact h

#print axioms compact_test

end Sharpness.Packing.Extension
