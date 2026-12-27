import SosDensity

/-! Coordinates and radii used by the three-point test. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open scoped Real SchwartzMap FourierTransform RealInnerProductSpace
open SchwartzMap LineDeriv FourierTransform
variable {d : ℕ}

open Finset
variable {A B : ℤ} {Y : Terms}

def radius (a : ℤ) := Real.sqrt ((iR a/iR S)/π)

theorem radius_pos (ha : 0 < iR A) : 0 < radius A :=
  Real.sqrt_pos.mpr (div_pos (div_pos ha scale_pos) Real.pi_pos)

theorem radius_lower {x : Space d} (h : radius A ≤ ‖x‖) : iR A ≤ iR S * rad x := by
  have hh := (Real.sqrt_le_iff.mp h).2
  exact (div_le_iff₀' scale_pos).mp ((div_le_iff₀' Real.pi_pos).mp hh)

theorem radius_upper (hb : 0 ≤ iR B) {x : Space d} (h : ‖x‖ ≤ radius B) :
    iR S * rad x ≤ iR B := by
  rw [radius,Real.le_sqrt (norm_nonneg _) (div_nonneg (div_nonneg hb scale_pos.le)
    Real.pi_pos.le),le_div_iff₀' Real.pi_pos,le_div_iff₀' scale_pos] at h
  exact h

def coord (x : Space d) : Vec d := fun i => Real.sqrt π * x i

theorem dot_coord (x y : Space d) : dot (coord x) (coord y) = π * ⟪x,y⟫ := by
  rw [dot,PiLp.inner_apply,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply]
  unfold coord
  rw [mul_mul_mul_comm,Real.mul_self_sqrt Real.pi_pos.le]

theorem size_coord (x : Space d) : size (coord x) = rad x := by
  rw [size,dot_coord,real_inner_self_eq_norm_sq,rad]

theorem cauchy (x y : Space d) :
    (π * ⟪x,y⟫)*(π * ⟪x,y⟫) ≤ rad x * rad y := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs,mul_pow] at h
  rw [rad,rad,mul_mul_mul_comm,mul_mul_mul_comm π _ π,← pow_two ⟪x,y⟫]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem tri_dist (x y : Space d) :
    rad (x-y) = rad x + rad y - π * ⟪x,y⟫ - π * ⟪x,y⟫ := by
  simp only [rad,norm_sub_sq_real]
  ring

theorem whole_symm (x y t : ℝ) (Y : Terms) :
    whole iR x y t Y = whole iR y x t Y := by
  have he (m : Bi) : correlate iR x y m = correlate iR y x m := by
    induction m with
    | nil => rfl
    | cons r m ih =>
      change eval iR x r * eval iR y r + correlate iR x y m =
        eval iR y r * eval iR x r + correlate iR y x m
      rw [ih,mul_comm]
  unfold whole
  have ha (z : Piece) :
      correlate iR x y z.rows * angular iR z.k z.c x y t =
        correlate iR y x z.rows * angular iR z.k z.c y x t := by
    rw [he,angular,angular,mul_comm x y]
  simp_rw [ha]

def taper (B : ℤ) (x : Space d) := if ‖x‖ ≤ radius B then Real.exp (-rad x) else 0
def pairK (B : ℤ) (Y : Terms) (x y : Space d) :=
  iR rho * (taper B x * taper B y *
    whole iR (rad x) (rad y) (π*⟪x,y⟫) Y)

theorem pair_sum (hY : kernelsOk d Y = true) (B : ℤ) (x : Space d)
    (s : Finset (Space d)) :
    0 ≤ ∑ y ∈ s, ∑ z ∈ s, pairK B Y (x-y) (x-z) := by
  have hp := whole_psd hY s (fun i => coord (x-i)) (fun i => taper B (x-i))
  simp only [size_coord,dot_coord] at hp
  simpa only [pairK,mul_sum] using mul_nonneg rho_pos.le hp

#print axioms radius_lower
#print axioms cauchy
#print axioms pair_sum
end Sharpness.Packing.CdLS
