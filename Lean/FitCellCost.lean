import FitCellMap

/-! Residual on each small cell and its comparison with the predictor. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent
variable {Y : State d P} {i : Ix} {u v : Space d}

def rem (Y : State d P) (i : Ix) (z x : Space d) :=
  N i • (Y.w x - Y.field z) - A Y i z (coord Y i z x)

theorem slope_cost (hL : 1 ≤ length Y i) (h₁ : dist v u < rad Y i) (z : Space d) :
    ‖A Y i z v - A Y i z u‖^2 ≤
      (P.r/2)^2 * ((length Y i)⁻¹ * A2 Y i z) := by
  have hl := length_pos Y i
  have hi : (length Y i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  rw [dist_eq_norm] at h₁
  rw [← map_sub]
  have hv := ((A Y i z).le_opNorm (v-u)).trans
    (mul_le_mul_of_nonneg_left h₁.le (norm_nonneg _))
  apply (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
  rw [mul_pow,rad,div_eq_mul_inv,mul_pow]
  have he : ((length Y i)⁻¹)^2 ≤ (length Y i)⁻¹ := by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) hi
  calc
    _ ≤ A2 Y i z * ((P.r/2)^2 * (length Y i)⁻¹) := mul_le_mul
      (A2_le _ _ _) (mul_le_mul_of_nonneg_left he (sq_nonneg _))
      (by positivity) (A2_nn _ _ _)
    _ = _ := by ring

def localCost (Y : State d P) (i : Ix) (z v : Space d) :=
  2 * error Y i z v + 2*(P.r/2)^2 * ((length Y i)⁻¹ * A2 Y i z)

theorem localCost_nn (Y : State d P) (i : Ix) (z v : Space d) :
    0 ≤ localCost Y i z v := by
  have h₀ := A2_nn Y i z
  have h₁ := length_pos Y i
  unfold localCost error
  positivity

theorem cell_cost (hh : h i ≤ 1/2) (hz : ‖z‖ ≤ 1/2) (hL : P.r ≤ length Y i)
    (hl : 1 ≤ length Y i) (hx : x ∈ localSet Y i z)
    (hv : v ∈ ball (coord Y i z x) (rad Y i)) :
    ‖rem Y i z x‖^2 ≤ localCost Y i z v := by
  have he : V Y i z v = N i • (Y.w x - Y.field z) := by
    rw [V,cell_value hh hz hL hx hv]
  unfold rem
  rw [← he]
  apply (square_sub _ _ (A Y i z v)).trans
  unfold localCost error
  linarith only [slope_cost hl (mem_ball.mp hv) z]

theorem error_int (Y : State d P) (i : Ix) (z : Space d) :
    IntegrableOn (error Y i z) (ball (0 : Space d) 1) := by
  have hm : Measurable (error Y i z) := by
    have he : Measurable (fun v : Space d => (z,v)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def,Function.uncurry] using (error_meas Y i).comp he
  refine IntegrableOn.of_bound measure_ball_lt_top hm.aestronglyMeasurable
    ((2*N i + ‖A Y i z‖)^2) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
  rw [error,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [V,norm_smul,Real.norm_eq_abs,abs_of_pos (Npos _),mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Npos _).le
    exact (norm_sub_le _ _).trans (by linarith only [Y.field_bound (z+h i • v),Y.field_bound z])
  · rw [mem_ball,dist_zero_right] at hv
    exact ((A Y i z).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hv.le)

#print axioms cell_cost
#print axioms error_int
end Tangent
end Sharpness.Packing.Rigid
