import LowDigits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp

/-! An explicit integer certificate for a cosine. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace Sharpness.Packing.Li.Pack
open Real Finset Nat

def piN : ℕ := 314159265358979323846
def piD : ℕ := 10^20

def denom (v : ℕ) := (20:ℕ).factorial*v^20

def numer (u v : ℕ) : ℤ :=
  total (fun i => (-1)^i * (u:ℤ)^(2*i) * v^(20-2*i) *
    ((20:ℕ).factorial / (2*i).factorial : ℕ)) 11

def quadZ (p : ℤ) (q : ℕ) := 2*(2*p^2 - (q:ℤ)^2)^2 - (q:ℤ)^4

noncomputable def twice (x : ℝ) := 2*x^2-1

theorem numer_eq (u : ℕ) {v : ℕ} (hv : 0 < v) :
    (numer u v : ℝ) / denom v =
      ∑ i ∈ range 11, (-1:ℝ)^i * ((u:ℝ)/v)^(2*i) / (2*i).factorial := by
  have ht (f : ℕ → ℤ) : total f 11 = ∑ i ∈ range 11, f i :=
    (total_eq f 11).trans (Fin.sum_univ_eq_sum_range f _)
  rw [numer,ht,Int.cast_sum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have h : 2*i ≤ 20 := by have := mem_range.mp hi;omega
  have he : (20:ℕ).factorial / (2*i).factorial * (2*i).factorial = (20:ℕ).factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial h)
  have hr : (((20:ℕ).factorial / (2*i).factorial:ℕ):ℝ) * (2*i).factorial =
      (20:ℕ).factorial := by exact_mod_cast he
  have hp := Nat.factorial_pos (2*i)
  have hpow : (v:ℝ)^(20-2*i) * v^(2*i) = (v:ℝ)^20 := by
    rw [← pow_add,Nat.sub_add_cancel h]
  rw [← div_eq_mul_inv,denom]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_neg,Int.cast_one,
    Nat.cast_mul,Nat.cast_pow,div_pow]
  have := Nat.factorial_pos 20
  field_simp
  linear_combination ((u:ℝ)^(2*i) * ((v:ℝ)^(20-2*i) * v^(2*i))) * hr +
    ((u:ℝ)^(2*i) * (20:ℕ).factorial) * hpow

theorem quadZ_eq (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (quadZ p q:ℝ) / (q:ℝ)^4 = twice (twice ((p:ℝ)/q)) := by
  unfold quadZ twice
  push_cast
  field_simp

theorem twice_close {x y δ : ℝ} (hy : |y| ≤ 1) (hδ : δ ≤ 1)
    (h : |x-y| ≤ δ) : |twice x - twice y| ≤ 6*δ := by
  have hp : 0 ≤ δ := (abs_nonneg _).trans h
  have hx : |x| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub x y]
  have hu : |x+y| ≤ 3 := (abs_add_le _ _).trans (by linarith)
  rw [show twice x - twice y = 2*(x-y)*(x+y) by unfold twice;ring,abs_mul,abs_mul,
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  nlinarith [mul_le_mul h hu (abs_nonneg _) hp]

#print axioms numer_eq
#print axioms quadZ_eq
#print axioms twice_close
end Sharpness.Packing.Li.Pack
