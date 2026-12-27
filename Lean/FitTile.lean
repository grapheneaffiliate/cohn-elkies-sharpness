import FitRescale

/-! Recover two vertex values from an entire pair of small cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace RigidPair
open Tangent
variable {Y : State d P} {v u : Space d} {a b t ε : ℝ}

theorem get_value (hx : x ∈ Y.s) (hz : ‖z‖ < 1)
    (hv : dist z (scale Y Y.p x) < ρ Y + ρ Y) :
    Y.field z = Y.w x := by
  have hi : Y.realPoint z ∈ ball Y.p Y.R := by
    rw [mem_ball,State.point_rad]
    exact mul_lt_of_lt_one_right Y.pos hz
  have he : Y.realPoint z ∈ ball x (P.r/2) := by
    rw [mem_ball,normalized_dist,mul_comm,← lt_div_iff₀ Y.pos]
    rw [ρ,← add_div,show P.r/4+P.r/4 = P.r/2 by ring] at hv
    exact hv
  rw [State.field,State.raw,Extension.core Y.good Y.large hi,Y.good.identity hx he]

theorem get_pair (hx : x ∈ nearSet Y) (hy : y ∈ nearSet Y)
    (hz : z ∈ ball (scale Y Y.p x) (ρ Y)) (hv : v ∈ ball (scale Y x y) (ρ Y)) :
    Y.field z = Y.w x ∧ Y.field (z+v) = Y.w y := by
  have h₁ : ‖z‖ < 1/4 := by
    have h := in_small hx (c:=Y.p) (by rw [dist_self];have := Y.pos;positivity) hz
    simpa only [mem_ball,dist_zero_right] using h
  have h₂ : ‖v‖ < 1/4 := by
    simpa only [mem_ball,dist_zero_right] using in_small hy (in_window.mp hx).2.le hv
  have he : scale Y Y.p y = scale Y Y.p x + scale Y x y := by
    rw [scale,scale,scale,← smul_add,show x-Y.p+(y-x) = y-Y.p by abel]
  rw [mem_ball] at hz hv
  refine ⟨get_value (in_window.mp hx).1 (by linarith) (by linarith [rho_pos Y]),
    get_value (in_window.mp hy).1 (by linarith [norm_add_le z v]) ?_⟩
  rw [he]
  exact (dist_add_add_le _ _ _ _).trans_lt (add_lt_add hz hv)

def lin (Y : State d P) (x y : Space d) :=
  ⟪Y.w y - Y.w x, scale Y x y⟫

theorem cell_drift (hx : x ∈ nearSet Y) (hy : y ∈ nearSet Y)
    (hz : z ∈ ball (scale Y Y.p x) (ρ Y)) (hv : v ∈ ball (scale Y x y) (ρ Y)) :
    |lin Y x y| ≤ drift Y v v z + 2*ρ Y := by
  obtain ⟨e,e'⟩ := get_pair hx hy hz hv
  have h : ‖Y.w y - Y.w x‖ ≤ 2 := by
    rw [← e,← e']
    exact (norm_sub_le _ _).trans (by linarith [Y.field_bound z,Y.field_bound (z+v)])
  have hl : |⟪Y.w y-Y.w x,scale Y x y - v⟫| ≤ 2*ρ Y :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul h
      (by rw [← dist_eq_norm,dist_comm];exact (mem_ball.mp hv).le)
      (norm_nonneg _) (by norm_num))
  rw [inner_sub_right] at hl
  unfold lin drift
  rw [e',e]
  have hb := abs_sub_le ⟪Y.w y-Y.w x,scale Y x y⟫ ⟪Y.w y-Y.w x,v⟫ 0
  rw [sub_zero,sub_zero] at hb
  linarith only [hl,hb]

#print axioms cell_drift
end RigidPair
end Sharpness.Packing.Rigid
