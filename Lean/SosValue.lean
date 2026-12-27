import SosPack
import Sharpness.CEDensityScale
import Mathlib.Analysis.Real.Pi.Bounds

/-! From the integer value at zero to the density of unit balls. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open scoped Real SchwartzMap FourierTransform RealInnerProductSpace
open SchwartzMap LineDeriv FourierTransform
variable {d : ℕ}

open Finset
variable {A B : ℤ} {p q : Row} {Y : Terms}

def obj (p : Row) (Y : Terms) : ℤ :=
  let z := cst 0
  (eval cst z p + cst rho * whole cst z z z Y).z

def mass (q : Row) := rho * ent q 0

theorem objective (p : Row) (Y : Terms) : iR (obj p Y) = loss p Y := by
  have z : Good 0 1 (fun _ : Fin 1 => (1:ℝ)) (cst 0) 0 := by
    simpa only [Int.cast_zero] using
      (good_cst (v:=fun _ : Fin 1 => (1:ℝ)) (w:=0) (n:=1) 0)
  obtain ⟨α,h,c,e,_,_,hz,ha⟩ := (z.eval p).add ((good_cst rho).mul (good_whole z z z Y))
  unfold obj loss
  rw [hz]
  refine Eq.trans ?_ ha.symm
  simp [iR,Li.Pack.place,mon]

theorem Rule.loss_pos (h : Rule d A B p q Y) : 0 < loss p Y := by
  have hk := pair_sum h.angular B (0 : Space d) {0}
  simp only [sum_singleton,sub_self] at hk
  rw [← h.origin_value]
  exact add_pos_of_pos_of_nonneg h.test.first_pos hk

theorem Rule.mass_pos (h : Rule d A B p q Y) : 0 < iR (mass q) := by
  change 0 < ((rho*ent q 0:ℤ):ℝ)
  rw [Int.cast_mul]
  exact mul_pos rho_pos h.origin

theorem Rule.normalized (h : Rule d A B p q Y) (hd : 0 < d) :
    LowRanks.ballVolume d * (density d 2).toReal ≤
    LowRanks.ballVolume d * (radius A/2)^d * (iR (obj p Y)/iR (mass q)) := by
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.bound hd)
  rw [ENNReal.toReal_ofReal (div_pos h.loss_pos (mul_pos rho_pos h.origin)).le] at hb
  rw [density_scale_real d _ 2 (radius_pos h.lo) (by norm_num),← mul_assoc,objective]
  have hm : iR (mass q) = iR rho * iR (ent q 0) := Int.cast_mul _ _
  rw [hm]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg ENNReal.toReal_nonneg
    (pow_nonneg (div_pos (radius_pos h.lo) (by norm_num)).le _))

theorem pi_radius (ha : 0 < iR A) : π * (radius A)^2 = iR A / iR S := by
  rw [radius,Real.sq_sqrt (div_pos (div_pos ha scale_pos) Real.pi_pos).le,
    mul_div_cancel₀ _ Real.pi_ne_zero]

theorem factor_three (ha : 0 < iR A) :
    LowRanks.ballVolume 3 * (radius A/2)^3 = iR A / iR S / 6 * radius A := by
  rw [LowRanks.volume_three,← pi_radius ha]
  ring

theorem factor_four (ha : 0 < iR A) :
    LowRanks.ballVolume 4 * (radius A/2)^4 = (iR A / iR S)^2 / 32 := by
  rw [LowRanks.volume_four,← pi_radius ha]
  ring

theorem radius_cap (h : A*10^10 ≤ 31415926536*S) : radius A ≤ 10000001 / 10000000 := by
  have hx : iR A/iR S ≤ (31415926536:ℝ)/10^10 := by
    rw [div_le_div_iff₀ scale_pos (by norm_num)]
    unfold iR
    exact_mod_cast h
  rw [radius,Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  rw [div_le_iff₀ Real.pi_pos]
  exact hx.trans (by linarith only [Real.pi_gt_d20])

#print axioms objective
#print axioms Rule.normalized
#print axioms radius_cap
end Sharpness.Packing.CdLS
