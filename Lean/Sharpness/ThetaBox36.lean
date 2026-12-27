import Sharpness.ThetaBox
import Sharpness.ThetaTable

/-! Exact four-square counts through degree 36, using two checked convolutions. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Sharpness.ThetaFour
noncomputable section
open Sharpness.Tables PowerSeries

private def line36 : PowerSeries ℝ :=
  ∑ i ∈ Finset.Icc (-(6 : ℤ)) (6 : ℤ), (X : PowerSeries ℝ)^((i^2).toNat)

private theorem line36_fits :
    Fits 36 line36 [1,2,0,0,2,0,0,0,0,2,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2] := by
  have h : check 36 [1,2,0,0,2,0,0,0,0,2,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,2]
      (fun k => ∑ i ∈ Finset.Icc (-(6 : ℤ)) (6 : ℤ),
        if k = (i^2).toNat then (1 : ℤ) else 0) = true := by decide +kernel
  intro j hj
  rw [checked h j hj,line36,map_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_X_pow]
  split <;> simp

private theorem plane36_fits :
    Fits 36 (line36^2) [1,4,4,0,4,8,0,0,4,4,8,0,0,8,0,0,4,8,4,0,8,0,0,0,0,12,8,0,0,8,0,0,4,0,8,0,4] :=
  line36_fits.sq (by decide +kernel)

private theorem fourth36_fits :
    Fits 36 (line36^4) [1,8,24,32,24,48,96,64,24,104,144,96,96,112,192,192,24,144,312,160,144,256,288,192,96,248,336,320,192,240,576,256,24,384,432,384,312] := by
  rw [show 4 = 2*2 by rfl,pow_mul]
  exact plane36_fits.sq (by decide +kernel)

theorem raw36 : Fits 36 (PowerSeries.mk rawCount) [1,8,24,32,24,48,96,64,24,104,144,96,96,112,192,192,24,144,312,160,144,256,288,192,96,248,336,320,192,240,576,256,24,384,432,384,312] := by
  intro j hj
  rw [coeff_mk,rawCount_eq_coeff (B := 6) (j := j) (by omega)]
  exact fourth36_fits j hj

#print axioms raw36
end
end Sharpness.ThetaFour
