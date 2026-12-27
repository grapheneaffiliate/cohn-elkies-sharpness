import Sharpness.CESmoothing

/-! Real Fourier phase and product identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

def phase (x w : Space d) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * ⟪x,w⟫ : ℝ) * Complex.I)

theorem phase_norm (x w : Space d) : ‖phase x w‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

theorem phase_add (x w v : Space d) : phase x (w+v) = phase x w * phase x v := by
  unfold phase
  rw [inner_add_right, mul_add, Complex.ofReal_add, add_mul,Complex.exp_add]

theorem phase_transform (f : Space d → ℂ) (w : Space d) :
    𝓕 f w = ∫ x, phase x w * f x := by
  rw [Real.fourier_eq']
  rfl

theorem phase_joint : Continuous (fun q : Space d × Space d => phase q.1 q.2) := by
  unfold phase
  fun_prop

#print axioms phase_norm
#print axioms phase_add
#print axioms phase_transform
#print axioms phase_joint

end Sharpness.Packing.Extension
