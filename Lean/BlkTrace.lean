import BlkChain

/-! An energy estimate from one point for the differential identity F′ = 2 g h. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


def state (f g : ℝ → ℝ) (k : ℝ) := fun t => g t ^ 2 + k * f t ^ 2

theorem state_cont (hf : Continuous f) (hg : Continuous g) (k : ℝ) :
    Continuous (state f g k) :=
  (hg.pow 2).add (continuous_const.mul (hf.pow 2))

theorem state_integral (hf : Continuous f) (hg : Continuous g) (k a b : ℝ) :
    (∫ t in a..b, state f g k t) = energy g a b + k * energy f a b := by
  have hi : IntervalIntegrable (fun x => g x ^ 2) volume a b := (hg.pow 2).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x => k * f x ^ 2) volume a b :=
    ((hf.pow 2).intervalIntegrable _ _).const_mul k
  unfold state energy
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul]

theorem trace_step (hg : Continuous g) (hh : Continuous h)
    (p : ∀ t, HasDerivAt F (2*g t*h t) t) (hK : 0 ≤ K)
    (hxy : x ≤ y) (hx : a ≤ x) (hy : y ≤ b) :
    K * |F y - F x| ≤ energy g a b + K^2 * energy h a b := by
  have hc : Continuous (fun t => 2*g t*h t) := (continuous_const.mul hg).mul hh
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => p t)
    (hc.intervalIntegrable x y)
  rw [← he]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hxy) hK).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ ≤ (∫ t in x..y, state h g (K^2) t) := by
      refine intervalIntegral.integral_mono_on hxy
        ((continuous_const.mul hc.abs).intervalIntegrable _ _)
        ((state_cont hh hg _).intervalIntegrable _ _) ?_
      intro t _
      rw [← abs_of_nonneg hK,← abs_mul]
      unfold state
      rw [abs_of_nonneg hK]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (g t + K*h t)],
        by nlinarith [sq_nonneg (g t - K*h t)]⟩
    _ ≤ _ := by
      rw [state_integral hh hg]
      exact add_le_add (energy_mono hg hx hy)
        (mul_le_mul_of_nonneg_left (energy_mono hh hx hy) (sq_nonneg _))

theorem trace_control (hg : Continuous g) (hh : Continuous h)
    (p : ∀ t, HasDerivAt F (2*g t*h t) t) (hK : 0 ≤ K)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    K * (F x - F y) ≤ energy g a b + K^2 * energy h a b := by
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) hK).trans ?_
  rcases le_total y x with e|e
  · exact trace_step hg hh p hK e hy.1 hx.2
  rw [abs_sub_comm]
  exact trace_step hg hh p hK e hx.1 hy.2


#print axioms state_integral
#print axioms trace_control
end Sharpness.Packing.Clamp
