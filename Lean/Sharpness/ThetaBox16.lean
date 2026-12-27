import Sharpness.ThetaBox
import Sharpness.ThetaTable

/-! Exact four-square counts through degree 16, using two checked convolutions. -/

set_option autoImplicit false
namespace Sharpness.ThetaFour
noncomputable section
open Sharpness.Tables PowerSeries

private def line16 : PowerSeries ℝ :=
  ∑ i ∈ Finset.Icc (-(4 : ℤ)) (4 : ℤ), (X : PowerSeries ℝ)^((i^2).toNat)

private theorem line16_fits :
    Fits 16 line16 [1,2,0,0,2,0,0,0,0,2,0,0,0,0,0,0,2] := by
  have h : check 16 [1,2,0,0,2,0,0,0,0,2,0,0,0,0,0,0,2]
      (fun k => ∑ i ∈ Finset.Icc (-(4 : ℤ)) (4 : ℤ),
        if k = (i^2).toNat then (1 : ℤ) else 0) = true := by decide +kernel
  intro j hj
  rw [checked h j hj,line16,map_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_X_pow]
  split <;> simp

private theorem plane16_fits :
    Fits 16 (line16^2) [1,4,4,0,4,8,0,0,4,4,8,0,0,8,0,0,4] :=
  line16_fits.sq (by decide +kernel)

private theorem fourth16_fits :
    Fits 16 (line16^4) [1,8,24,32,24,48,96,64,24,104,144,96,96,112,192,192,24] := by
  rw [show 4 = 2*2 by rfl,pow_mul]
  exact plane16_fits.sq (by decide +kernel)

theorem raw16 (j : ℕ) (hj : j ≤ 16) :
    rawCount j = (([1,8,24,32,24,48,96,64,24,104,144,96,96,112,192,192,24] :
      List ℤ)[j]?.getD 0 : ℤ) := by
  rw [rawCount_eq_coeff (B := 4) (j := j) (by omega)]
  exact fourth16_fits j hj

theorem raw16_fits :
    Fits 16 (U+V) [1,8,24,32,24,48,96,64,24,104,144,96,96,112,192,192,24] := by
  intro j hj
  rw [← raw_eq]
  exact raw16 j hj

theorem raw16_reject : rawCount 16 ≠ 25 := by
  rw [raw16 16 le_rfl]
  norm_num

#print axioms raw16
#print axioms raw16_fits
#print axioms raw16_reject
end
end Sharpness.ThetaFour
