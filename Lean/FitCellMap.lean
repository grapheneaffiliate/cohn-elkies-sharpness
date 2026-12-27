import FitCells

/-! The cell of a vertex in normalized tangent coordinates. -/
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
variable {Y : State d P} {i : Ix} {u v : Space d}

def center (Y : State d P) (z : Space d) := Y.realPoint z
def coord (Y : State d P) (i : Ix) (z x : Space d) :=
  (length Y i)⁻¹ • (x-center Y z)
def rad (Y : State d P) (i : Ix) := P.r/2 / length Y i
def localSet (Y : State d P) (i : Ix) (z : Space d) :=
  window Y.s (center Y z) (length Y i / 2)

theorem rad_pos (Y : State d P) (i : Ix) : 0 < rad Y i :=
  div_pos (half_pos P.hr) (length_pos _ _)

theorem coord_sub (Y : State d P) (i : Ix) (z x y : Space d) :
    coord Y i z x - coord Y i z y = (length Y i)⁻¹ • (x-y) := by
  rw [coord,coord,← smul_sub,sub_sub_sub_cancel_right]

theorem coord_dist (Y : State d P) (i : Ix) (z x y : Space d) :
    dist (coord Y i z x) (coord Y i z y) = dist x y / length Y i := by
  rw [dist_eq_norm,coord_sub,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos (length_pos _ _),inv_mul_eq_div,← dist_eq_norm]

theorem coord_sep (hx : x ∈ localSet Y i z) (hy : y ∈ localSet Y i z) (hne : x ≠ y) :
    rad Y i + rad Y i ≤ dist (coord Y i z x) (coord Y i z y) := by
  rw [coord_dist,rad,← add_div,add_halves]
  exact div_le_div_of_nonneg_right (Y.good.sep (in_window.mp hx).1 (in_window.mp hy).1 hne)
    (length_pos _ _).le

theorem coord_ball (hL : P.r ≤ length Y i) (hx : x ∈ localSet Y i z) :
    ball (coord Y i z x) (rad Y i) ⊆ ball (0 : Space d) 1 := by
  have h₁ := length_pos Y i
  apply window_ball
  rw [dist_zero_right,coord,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h₁,
    inv_mul_eq_div,← dist_eq_norm,rad,← add_div,div_le_one h₁]
  exact by linarith only [hL,(in_window.mp hx).2]

theorem coord_point (Y : State d P) (i : Ix) (z x v : Space d) :
    dist (Y.realPoint (z+h i • v)) x = length Y i * dist v (coord Y i z x) := by
  have h₁ := length_pos Y i
  have hn : ‖length Y i‖ = length Y i := Real.norm_of_nonneg h₁.le
  rw [dist_eq_norm,dist_eq_norm,← hn,← norm_smul,smul_sub,coord,
    smul_inv_smul₀ h₁.ne',center,State.realPoint,State.realPoint,length,mul_smul,smul_add]
  congr 1
  abel

theorem cell_value (hh : h i ≤ 1/2) (hz : ‖z‖ ≤ 1/2)
    (hL : P.r ≤ length Y i) (hx : x ∈ localSet Y i z) (hv : v ∈ ball (coord Y i z x) (rad Y i)) :
    Y.field (z+h i • v) = Y.w x := by
  have h₀ := length_pos Y i
  have h₁ : Y.realPoint (z+h i • v) ∈ ball x (P.r/2) := by
    rw [mem_ball,coord_point]
    rw [mem_ball,rad,lt_div_iff₀ h₀,mul_comm] at hv
    exact hv
  have h₂ : Y.realPoint (z+h i • v) ∈ ball Y.p Y.R := by
    rw [mem_ball,State.point_rad]
    refine mul_lt_of_lt_one_right Y.pos ((norm_add_le _ _).trans_lt ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hpos _)]
    have h₃ := coord_ball hL hx hv
    rw [mem_ball,dist_zero_right] at h₃
    linarith only [hz,h₃,hh,mul_lt_of_lt_one_right (hpos i) h₃]
  rw [State.field,State.raw,Extension.core Y.good Y.large h₂,
    Y.good.identity (in_window.mp hx).1 h₁]

#print axioms cell_value
end Tangent
end Sharpness.Packing.Rigid
