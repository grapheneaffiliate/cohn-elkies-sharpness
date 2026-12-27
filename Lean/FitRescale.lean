import FitMacro

/-! Cells of fixed physical radius, in macroscopic coordinates. -/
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

def scale (Y : State d P) (c x : Space d) := Y.R⁻¹ • (x-c)
def ρ (Y : State d P) := P.r/4 / Y.R
def nearSet (Y : State d P) := window Y.s Y.p (Y.R/16)
def coreSet (Y : State d P) := window Y.s Y.p (Y.R/32)

theorem rho_pos (Y : State d P) : 0 < ρ Y := div_pos (by linarith [P.hr]) Y.pos

theorem scale_sep (hx : x ∈ Y.s) (hy : y ∈ Y.s) (hne : x ≠ y) (c : Space d) :
    ρ Y + ρ Y ≤ dist (scale Y c x) (scale Y c y) := by
  rw [scale,scale,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos Y.pos,inv_mul_eq_div,← dist_eq_norm,ρ,← add_div]
  exact div_le_div_of_nonneg_right (by linarith [P.hr,Y.good.sep hx hy hne]) Y.pos.le

theorem scale_norm (Y : State d P) (c x : Space d) :
    ‖scale Y c x‖ = dist x c / Y.R := by
  rw [scale,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos Y.pos,
    inv_mul_eq_div,← dist_eq_norm]

theorem in_small (hx : x ∈ nearSet Y) (hc : dist c Y.p ≤ Y.R/16) :
    ball (scale Y c x) (ρ Y) ⊆ ball (0 : Space d) (1/4) := by
  refine window_ball ?_
  rw [dist_zero_right,scale_norm,ρ,← add_div,div_le_iff₀ Y.pos]
  linarith only [(in_window.mp hx).2,hc,Y.large,dist_triangle x Y.p c,dist_comm Y.p c,Y.pos]

theorem near_large (Y : State d P) : nearSet Y ⊆ window Y.s Y.p (6*Y.R) :=
  window_mono (by rw [dist_self];linarith [Y.pos])

theorem near_core (Y : State d P) : coreSet Y ⊆ nearSet Y :=
  window_mono (by rw [dist_self];linarith [Y.pos])

theorem normalized_dist (Y : State d P) (v x : Space d) :
    dist (Y.realPoint v) x = Y.R * dist v (scale Y Y.p x) := by
  have he : Y.realPoint (scale Y Y.p x) = x := by
    rw [State.realPoint,scale,smul_inv_smul₀ Y.pos.ne',sub_add_cancel]
  exact (congrArg (dist (Y.realPoint v)) he).symm.trans (Y.point_dist _ _)

#print axioms scale_sep
#print axioms normalized_dist
end RigidPair
end Sharpness.Packing.Rigid
