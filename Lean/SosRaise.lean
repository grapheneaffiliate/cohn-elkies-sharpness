import SosAngles
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! An integer recurrence for the radial Gaussian Fourier transform.
The nth row represents 2ⁿ times the polynomial multiplying the Gaussian. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Sharpness.Packing.CdLS

def step : ℤ → ℤ → Row → Row
  | _,b,[] => [b]
  | D,b,a::t => (b+D*a)::step (D+2) (-2*a) t

def lag (d : ℕ) : ℕ → Row
  | 0 => [1]
  | k+1 => step (d+2*(k:ℤ)) 0 (lag d k)

theorem eval_nil (x : ℝ) : eval iR x [] = 0 := by simp [eval,horner,iR]
theorem eval_cons (x : ℝ) (a : ℤ) (r : Row) :
    eval iR x (a::r) = a + x * eval iR x r := by
  cases r with
  | nil => rw [eval_nil];simp [eval,horner,iR]
  | cons => rfl

theorem step_eval (D b : ℤ) (r : Row) (x : ℝ) :
    ∃ z, HasDerivAt (fun y : ℝ => eval iR y r) z x ∧
      eval iR x (step D b r) = b + (D-2*x)*eval iR x r + 2*x*z := by
  induction r generalizing D b with
  | nil =>
    refine ⟨0,?_,?_⟩
    · simp_rw [eval_nil]; exact hasDerivAt_const _ _
    · rw [step,eval_cons,eval_nil];ring
  | cons a t ih =>
    obtain ⟨z,hz,he⟩ := ih (D+2) (-2*a)
    refine ⟨eval iR x t + x*z,?_,?_⟩
    · simp_rw [eval_cons]
      simpa using (((hasDerivAt_id' x).mul hz).const_add (a:ℝ))
    · rw [step,eval_cons,he,eval_cons]
      push_cast
      ring

theorem lag_eval (d k : ℕ) (x : ℝ) :
    ∃ z, HasDerivAt (fun y : ℝ => eval iR y (lag d k)) z x ∧
      eval iR x (lag d (k+1)) = (d+2*k-2*x)*eval iR x (lag d k) + 2*x*z := by
  obtain ⟨z,hz,h⟩ := step_eval (d+2*(k:ℤ)) 0 (lag d k) x
  refine ⟨z,hz,?_⟩
  rw [lag,h]
  push_cast
  ring

#print axioms step_eval
#print axioms lag_eval
end Sharpness.Packing.CdLS
