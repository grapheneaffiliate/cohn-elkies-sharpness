import WinLeibniz

/-! The Gaussian along a line solves a scalar first-order equation with affine coefficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def velocity (e x : Space d) := -2*π*⟪x,e⟫
def accel (e : Space d) := -2*π*‖e‖^2

theorem vel_line (x e : Space d) (t : ℝ) :
    velocity e (line x e t) = velocity e x + t*accel e := by
  rw [velocity,line,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold velocity accel
  ring

theorem heat_line (x e : Space d) (t : ℝ) :
    heat π (line x e t) = Real.exp (-π*‖x‖^2 + t*velocity e x + t^2*(accel e/2)) := by
  rw [heat,line,norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold velocity accel
  congr 1
  ring

theorem dvel (x e : Space d) (t : ℝ) :
    HasDerivAt (fun u => velocity e (line x e u)) (accel e) t := by
  simp only [vel_line]
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (accel e)).const_add (velocity e x))

theorem dheat (x e : Space d) (t : ℝ) :
    HasDerivAt (fun u => heat π (line x e u))
      (velocity e (line x e t) * heat π (line x e t)) t := by
  simp only [heat_line,vel_line]
  have e₁ := hasDerivAt_id' t
  have h := ((((e₁.mul_const (velocity e x)).const_add (-π*‖x‖^2))).add
    ((e₁.pow 2).mul_const (accel e/2))).exp
  convert h using 1
  simp only [Pi.add_apply,Pi.pow_apply]
  ring


#print axioms heat_line
#print axioms dvel
#print axioms dheat
end Sharpness.Packing.Window
