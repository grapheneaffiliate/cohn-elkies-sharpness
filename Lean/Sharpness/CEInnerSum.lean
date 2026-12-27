import Sharpness.CEQuiet

/-! Restriction of the local sum to a translated inner window. -/
set_option autoImplicit false
open Metric
namespace Sharpness.Packing

theorem inner_sum {d : ℕ} {r R : ℝ} {f : Space d → ℂ}
    (hf : IntegrableOptimizer r f) (hr : 0 < r) (s : Finset (Space d))
    (z y : Space d) (hy : y ∈ ball (0 : Space d) (R-r)) :
    (∑ x ∈ s, if ‖y+z-x‖ ≤ 2*R+r then (f (y+z-x)).re else 0) ≤
      ∑ x ∈ (s.filter (fun x => dist x z < R)).image (fun x => x-z), (f (y-x)).re := by
  rw [Finset.sum_image sub_left_injective.injOn,Finset.sum_filter]
  rw [mem_ball,dist_zero_right] at hy
  have hz : dist (y+z) z = ‖y‖ := by rw [dist_eq_norm,add_sub_cancel_right]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : dist x z < R
  · have hdist : ‖y+z-x‖ ≤ 2*R+r := by
      rw [← dist_eq_norm]
      linarith only [hy,hr,hz,hx,dist_triangle_right (y+z) x z]
    rw [ite_eq_left hx,ite_eq_left hdist,show y+z-x = y-(x-z) by abel]
  · rw [ite_eq_right hx]
    split
    · refine hf.tail _ ?_
      rw [← dist_eq_norm,dist_comm]
      linarith only [hy,hz,hx,dist_triangle x (y+z) z]
    · exact le_rfl

#print axioms inner_sum
end Sharpness.Packing
