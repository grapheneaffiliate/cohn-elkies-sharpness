import WinRows

/-! The directional symbol keeps its fourth power on both sides of the Fourier swap. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def U (y : Space d) := ‖y‖^2
def Z (y ξ : Space d) := ⟪ξ,y⟫^4
def mass (f : Space d → ℂ) (y ξ : Space d) := ‖V f y ξ‖^2

def row (f : Space d → ℂ) (s c : ℝ) (y ξ : Space d) :=
  ((s*U y - U ξ)*Z y ξ + c*(U y)^5) * mass f y ξ

theorem U_nn (y : Space d) : 0 ≤ U y := sq_nonneg _
theorem Z_nn (y ξ : Space d) : 0 ≤ Z y ξ := by unfold Z; positivity
theorem mass_nn (f : Space d → ℂ) (y ξ : Space d) : 0 ≤ mass f y ξ := sq_nonneg _

theorem Z_comm (y ξ : Space d) : Z y ξ = Z ξ y := by rw [Z,Z,real_inner_comm]

theorem mass_comm (h : Side g f) (y ξ : Space d) : mass f y ξ = mass g ξ y := by
  rw [mass,mass,dual_norm h]

theorem inner_sq (y ξ : Space d) : ⟪ξ,y⟫^2 ≤ U y * U ξ := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ y) 2
  rw [sq_abs,mul_pow,mul_comm] at h
  exact h

theorem Z_le (y ξ : Space d) : Z y ξ ≤ (U y)^2 * (U ξ)^2 := by
  rw [Z,← mul_pow,show (4:ℕ)=2*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (inner_sq y ξ) 2

theorem axis_symbol (hs : 0 < σ) (hy : 0 < ‖y‖) (φ : Space d → ℂ) (n : ℕ) (ξ : Space d) :
    (σ * U y)^(2*n) * ‖mono (axis σ y) φ n ξ‖^2 =
      (2*π)^(2*n) * (⟪ξ,y⟫^(2*n)*‖φ ξ‖^2) := by
  have hp : 0 < σ * U y := by unfold U;positivity
  have he : (σ * U y) * (2*π*|⟪ξ,axis σ y⟫|) = 2*π*|⟪ξ,y⟫| := by
    rw [axis,real_inner_smul_right,abs_mul,abs_of_pos (by positivity : 0 < (σ * ‖y‖^2)⁻¹)]
    unfold U
    field_simp
  rw [mono_norm,mul_pow _ ‖φ ξ‖,← pow_mul,mul_comm n 2,← mul_assoc,← mul_pow,he,mul_pow,
    pow_mul |⟪ξ,y⟫|,sq_abs,← pow_mul,mul_assoc]


#print axioms mass_comm
#print axioms inner_sq
#print axioms Z_le
#print axioms axis_symbol
end Sharpness.Packing.Window
