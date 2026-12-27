import SpherePacking.Dim24.Uniqueness.Input.Roots
import Sharpness.CEExamples

/-! Zero-set identification outside the contact radius in dimension twenty-four. -/
set_option autoImplicit false
namespace Sharpness.Packing.Strict
open SpherePacking.Dim24

theorem leech_zero (x : Space 24) (hx : 2 ≤ ‖x‖) (hz : f x = 0) :
    ∃ n : ℕ, ‖x‖^2 = 2*n := by
  rw [f_eq_f_axisVec_norm] at hz
  obtain ⟨n,_,hn⟩ := norm_sq_eq_two_mul_of_f_axisVec_eq_zero_of_two_le _ hx hz
  exact ⟨n,hn⟩

#print axioms leech_zero
end Sharpness.Packing.Strict
