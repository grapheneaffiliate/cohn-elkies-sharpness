import Verified

/-! A quantitative bound on the square of the distance between matched points. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d n : ℕ} {r R T b a ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem change_dist (h₁ : dist x y < δ) (h₂ : dist u v < δ) :
    |dist x u - dist y v| < 2 * δ := by
  have ht₁ := dist_triangle x y u
  have ht₂ := dist_triangle y v u
  have ht₃ := dist_triangle y x v
  have ht₄ := dist_triangle x u v
  rw [dist_comm v u] at ht₂
  rw [dist_comm y x] at ht₃
  rw [abs_lt]
  constructor <;> linarith

theorem change_square (hR : 0 < R)
    (hx : ‖x‖ < R) (hy : ‖y‖ < R) (hu : ‖u‖ < R) (hv : ‖v‖ < R)
    (h₁ : dist x y < δ) (h₂ : dist u v < δ) (he : δ ≤ ε/(8*R)) :
    |dist y v ^ 2 - dist x u ^ 2| < ε := by
  have hm : dist y v + dist x u ≤ 4 * R := by
    linarith [dist_le_norm_add_norm x u,dist_le_norm_add_norm y v]
  rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (show 0 ≤ dist y v + dist x u by positivity),abs_sub_comm]
  have hd := change_dist h₁ h₂
  calc
    _ ≤ |dist x u - dist y v| * (4 * R) := mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    _ < (2 * δ) * (4*R) := mul_lt_mul_of_pos_right hd (by positivity)
    _ ≤ ε := by linarith only [(le_div_iff₀ (by positivity : 0 < 8*R)).mp he]

#print axioms change_dist
#print axioms change_square

end Sharpness.Packing.Stability
