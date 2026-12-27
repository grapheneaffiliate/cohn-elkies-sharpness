import Sharpness.ThetaUV
import Sharpness.ThetaCountsLaw
import Sharpness.ThetaParity

/-! The converted coefficients satisfy the radial summation formula in the
even and odd basis. The exact inequalities on those rows suffice for a
strict lower bound on the linear programming value. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Sharpness.Packing.Asym
open Finset ThetaFour ThetaParity
local notation "S" => PowerSeries ℝ

theorem coeffs_homogeneous (h : ℕ) (w : ℕ → ℝ) (X Y : S) :
    coeffs (homogeneous h w X Y) = evaluate h (rows h X Y) w := by
  funext j
  simp [coeffs,homogeneous,evaluate,rows]

theorem uv_formula {h : ℕ} {e : Space (4*h)} (he : ‖e‖ = 1) (w : ℕ → ℝ) :
    Formula (evaluate h (rows h U V) (toUV h w))
      (evaluate h (rows h U V) (toUV h (reverseRow h w))) (integerShell e) (integerShell e) := by
  have H := theta_exchange he w
  rw [Pair,homogeneous_toUV,homogeneous_toUV_swap,coeffs_homogeneous,coeffs_homogeneous] at H
  exact H

def uvCorrection (h : ℕ) (w p : ℕ → ℝ) (b : ℝ) (i : ℕ) :=
  toUV h w i - b * p i

theorem side_uv (h : ℕ) (M : ℕ → ℕ → ℝ) (w p : ℕ → ℝ) (b : ℝ) :
    side h M (evaluate h M p) (uvCorrection h w p b) b = evaluate h M (toUV h w) := by
  funext j
  simp only [side,uvCorrection,evaluate,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem uv_strict {h m : ℕ} (hh : 0 < h) {r c A b b' H H' : ℝ} (hr : 0 < r)
    (hr' : r^2 ≤ 2*(m:ℝ)) (w p E : ℕ → ℝ)
    (base : Baseline m h (rows h U V) (evaluate h (rows h U V) p) E c A)
    (left : Correction m h E (uvCorrection h w p b) c A b H)
    (right : Correction m h E (uvCorrection h (reverseRow h w) p b') c A b' H')
    (larger : b < b') :
    1 < LP (4*h) r := by
  let e := EuclideanSpace.basisFun (Fin (4*h)) ℝ ⟨0,by omega⟩
  have he : ‖e‖ = 1 := by simp [e]
  have hz : integerShell e 0 = 0 := by simp [integerShell]
  have hs (j : ℕ) (hj : 2*m ≤ j) : r ≤ ‖integerShell e j‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [integerShell_norm he]
    exact hr'.trans (by exact_mod_cast hj)
  apply strict_of_rows hr hz hs (shell_rows h U_nonneg V_nonneg U_odd V_even) base
    left right larger
  rw [side_uv,side_uv]
  exact uv_formula he w

/-! A concrete numerator from dimension 16 and its reversed counterpart. -/
def row16 (i : ℕ) : ℤ := ([5406721,10813442,16220155,10813444,5406722] : List ℤ)[i]?.getD 0

theorem uv_example :
    (List.range 5).map (toUVZ 4 row16) = [5406721,0,32440294,80,48660457] ∧
    (List.range 5).map (toUVZ 4 (fun i => row16 (4-i))) = [5406722,0,32440288,72,48660454] := by
  decide +kernel

theorem uv_bad_control :
    toUVZ 4 (fun i => if i = 1 then row16 i - 1 else row16 i) 1 = -2 := by
  decide +kernel

#print axioms coeffs_homogeneous
#print axioms uv_formula
#print axioms uv_strict
#print axioms uv_example
#print axioms uv_bad_control
end Sharpness.Packing.Asym
