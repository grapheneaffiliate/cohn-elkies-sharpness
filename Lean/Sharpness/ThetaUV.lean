import Sharpness.ThetaExchange
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The homogeneous change of variables in the two-sided certificate

Rows are indexed by increasing degree of the second variable. Interchanging
the arguments reverses the original row before the change of variables.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Sharpness.Packing.Asym
open Finset
local notation "S" => PowerSeries ℝ

def reverseRow (h : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ := w (h-i)

def toUV (h : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), w i * 2^i * (-1)^(j-i) * ((h-i).choose (j-i) : ℝ)

def toUVZ (h : ℕ) (w : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range (j+1), w i * 2^i * (-1)^(j-i) * ((h-i).choose (j-i) : ℤ)

theorem toUVZ_cast (h : ℕ) (w : ℕ → ℤ) (j : ℕ) :
    (toUVZ h w j : ℝ) = toUV h (fun i => (w i : ℝ)) j := by
  unfold toUVZ toUV
  push_cast
  rfl

theorem homogeneous_swap (h : ℕ) (w : ℕ → ℝ) (X Y : S) :
    homogeneous h w Y X = homogeneous h (reverseRow h w) X Y := by
  unfold homogeneous
  rw [← sum_range_reflect (fun i => w i • (Y^(h-i)*X^i)) (h+1)]
  refine sum_congr rfl fun i hi => ?_
  have ht := mem_range.mp hi
  rw [Nat.add_sub_cancel,show h-(h-i) = i by omega,mul_comm]
  rfl

private theorem basis_expansion (h : ℕ) (w : ℕ → ℝ) (U V : S) {i : ℕ} (hi : i ≤ h) :
    w i • ((U-V)^(h-i) * (2*V)^i) =
      ∑ j ∈ Ico i (h+1), (w i * 2^i * (-1)^(j-i) * ((h-i).choose (j-i) : ℝ)) •
        (U^(h-j) * V^j) := by
  rw [sub_eq_add_neg,add_comm U,add_pow,sum_mul,Finset.smul_sum,sum_Ico_eq_sum_range,
      show h+1-i=h-i+1 by omega]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_cancel_left, Nat.sub_add_eq, pow_add]
  simp only [PowerSeries.smul_eq_C_mul,map_mul,map_pow,map_natCast,map_neg,map_one,
    map_ofNat]
  rw [show -V = (-1:S)*V by ring,mul_pow]
  ring

theorem homogeneous_toUV (h : ℕ) (w : ℕ → ℝ) (U V : S) :
    homogeneous h w (U-V) (2*V) = homogeneous h (toUV h w) U V := by
  let f (i j : ℕ) : S :=
    (w i * 2^i * (-1)^(j-i) * ((h-i).choose (j-i) : ℝ)) • (U^(h-j) * V^j)
  calc
    _ = ∑ i ∈ range (h+1), ∑ j ∈ Ico i (h+1), f i j := by
      unfold homogeneous
      refine sum_congr rfl fun i hi => ?_
      exact basis_expansion h w U V (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = ∑ j ∈ range (h+1), ∑ i ∈ range (j+1), f i j := by
      simpa only [Nat.Ico_zero_eq_range] using sum_Ico_Ico_comm 0 (h+1) f
    _ = _ := by
      simp only [homogeneous,toUV,sum_smul,f]

theorem homogeneous_toUV_swap (h : ℕ) (w : ℕ → ℝ) (U V : S) :
    homogeneous h w (2*V) (U-V) = homogeneous h (toUV h (reverseRow h w)) U V :=
  (homogeneous_swap h w (U-V) (2*V)).trans (homogeneous_toUV h _ U V)

#print axioms toUVZ_cast
#print axioms homogeneous_swap
#print axioms homogeneous_toUV
#print axioms homogeneous_toUV_swap
end Sharpness.Packing.Asym
