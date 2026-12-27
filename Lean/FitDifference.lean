import FitDouble

/-! Blow-ups of the orbit of a graph displacement. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent
variable (X : ℕ → State d P)

def D (i : Ix) (v : Space d) : Hilbert d :=
  N i • ((X i.2).orbit (h i • v) - (X i.2).orbit 0)

@[simp] theorem Dzero (i : Ix) : D X i 0 = 0 := by simp [D]

theorem Dnorm (i : Ix) (x : Space d) :
    ‖D X i x‖ = N i * ‖(X i.2).orbit (h i • x) - (X i.2).orbit 0‖ := by
  rw [D,norm_smul,Real.norm_eq_abs,abs_of_pos (Npos _)]

theorem Ddiff (i : Ix) (x y : Space d) : ‖D X i x - D X i y‖ = ‖D X i (x-y)‖ := by
  have he := (X i.2).stationary (h i • (x-y)) 0 (h i • y)
  rw [smul_sub,sub_add_cancel,zero_add] at he
  rw [D,D,D,← smul_sub,sub_sub_sub_cancel_right,norm_smul,norm_smul,he,smul_sub]

theorem Dle (i : Ix) (x : Space d) :
    ‖D X i x‖ ≤ State.K P d * (‖x‖ + N i * (X i.2).R⁻¹) := by
  rw [Dnorm]
  apply (mul_le_mul_of_nonneg_left ((X i.2).increment (h i • x)) (Npos i).le).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hpos i)]
  exact le_of_eq (by rw [mul_left_comm, mul_add,← mul_assoc,Nh,one_mul])

theorem next_norm (k n : ℕ) (x : Space d) :
    ‖D X (k+1,n) (x+x)‖ = 2*‖D X (k,n) x‖ := by
  have h₁ : N (k+1,n) = 2 * N (k,n) := by simp only [N,pow_succ,mul_comm]
  have h₂ : h (k+1,n) + h (k+1,n) = h (k,n) := by
    unfold h
    rw [h₁,mul_inv]
    ring
  rw [Dnorm,Dnorm,smul_add,← add_smul,h₂,h₁,mul_assoc]

theorem mono_norm (k n : ℕ) (x : Space d) :
    ‖D X (k,n) x‖ ≤ ‖D X (k+1,n) x‖ := by
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (D X (k+1,n) (x+x)) (D X (k+1,n) x)
    (D X (k+1,n) 0)
  rw [Ddiff,Ddiff,Ddiff,sub_zero,sub_zero,add_sub_cancel_right,next_norm] at h₁
  linarith

#print axioms Ddiff
#print axioms mono_norm
end Tangent
end Sharpness.Packing.Rigid
