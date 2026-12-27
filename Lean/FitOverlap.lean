import FitBoost

/-! Estimate two local motions throughout space from their common observations. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

open RigidPair
variable {q ε a : ℝ} {f : Space d → Space d}

namespace Motion
variable {T U : Motion d}

def linearDiff (T U : Motion d) : Op d :=
  T.O.toLinearIsometry.toContinuousLinearMap - U.O.toLinearIsometry.toContinuousLinearMap

theorem diff_sub (T U : Motion d) (x y : Space d) :
    T x - U x - (T y - U y) = linearDiff T U (x-y) := by
  change T.O x+T.b-(U.O x+U.b)-(T.O y+T.b-(U.O y+U.b)) = T.O (x-y)-U.O (x-y)
  rw [map_sub,map_sub]
  abel

theorem extrapolate (T U : Motion d) (x y : Space d) :
    dist (T x) (U x) ≤ dist (T y) (U y) + ‖linearDiff T U‖*dist x y := by
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  refine (norm_le_norm_add_norm_sub (T y-U y) (T x-U x)).trans ?_
  rw [norm_sub_rev (T y-U y),diff_sub]
  exact add_le_add_right ((linearDiff T U).le_opNorm _) _

theorem overlap_slope (hL : 8*P.r ≤ L) (g : Good P s c (2*L))
    (h : ∀ x ∈ window s c (2*L), dist (T x) (U x) ≤ q) :
    ‖linearDiff T U‖*L ≤ 4*q := by
  have hr := P.hr
  have hp : 0 < L := by linarith
  obtain ⟨x,hx,hx'⟩ := g.cover c (by rw [mem_ball,dist_self];positivity)
  have ht := h x (in_window.mpr ⟨hx,by rw [dist_comm];linarith⟩)
  have hq := dist_nonneg.trans ht
  let D := linearDiff T U
  have hb : ‖D‖ ≤ (2*q + ‖D‖*(2*P.r))/L := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have hv' : dist (c+L • v) c = L := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos hp]
    obtain ⟨y,hy,hy'⟩ := g.cover (c+L • v) (by rw [mem_ball,hv'];linarith)
    have ht' := h y (in_window.mpr ⟨hy,by
      linarith [dist_triangle y (c+L • v) c,dist_comm y (c+L • v)]⟩)
    have he : ‖D (y-x)‖ ≤ 2*q := by
      change ‖linearDiff T U (y-x)‖ ≤ _
      rw [← diff_sub]
      rw [dist_eq_norm] at ht ht'
      linarith only [ht,ht',norm_sub_le (T y - U y) (T x - U x)]
    have hd : ‖L • v-(y-x)‖ ≤ 2*P.r := by
      rw [show L • v-(y-x) = (c+L • v-y)-(c-x) by abel]
      rw [dist_eq_norm] at hx' hy'
      linarith only [hx',hy',norm_sub_le (c+L • v-y) (c-x)]
    rw [le_div_iff₀ hp,mul_comm,← abs_of_pos hp,← Real.norm_eq_abs,← norm_smul,← map_smul]
    refine (norm_le_norm_add_norm_sub (D (y-x)) (D (L • v))).trans (add_le_add he ?_)
    rw [norm_sub_rev,← map_sub]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  change ‖D‖*L ≤ _
  linarith only [(le_div_iff₀ hp).mp hb,mul_le_mul_of_nonneg_left
    (show 2*P.r ≤ L/2 by linarith) (norm_nonneg D)]

#print axioms overlap_slope
end Motion
end Sharpness.Packing.Rigid
