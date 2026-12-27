import Sharpness.CuspTailExp
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Max

/-!
# Integer finite checks for a positive lower bound at every later shell

For a positive rational Eisenstein coefficient a/b the finite test uses
the natural number (|bP(j) - aσ(j)| + j^h - 1) / j^h at every 1 ≤ j ≤ h.
Heights and coefficient extraction remain explicit hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Sharpness.Cusp
open Finset

variable {h m n a b : ℕ} {M η : ℝ} {P : ℕ → ℤ}

def divisorSum (h n : ℕ) : ℕ := ∑ j ∈ n.divisors, j^(2*h-1)

def remainder (h a b : ℕ) (P : ℕ → ℤ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (P n : ℝ) - (a:ℝ) / b * divisorSum h n

def numerator (h a b : ℕ) (P : ℕ → ℤ) (j : ℕ) : ℕ :=
  ((b:ℤ) * P j - (a:ℤ) * divisorSum h j).natAbs

def budget (h a b : ℕ) (P : ℕ → ℤ) : ℕ :=
  ∑ j ∈ Icc 1 h, (numerator h a b P j + j^h - 1) / j^h

theorem ceil_bound (x z : ℕ) (hz : 0 < z) :
    x ≤ ((x+z-1)/z) * z := by
  rw [mul_comm]
  have ht := Nat.mod_add_div (x+z-1) z
  have hm := Nat.mod_lt (x+z-1) hz
  omega

theorem budget_bound (h a : ℕ) (hb : 0 < b) (P : ℕ → ℤ) :
    (b:ℝ) * firstSum h (remainder h a b P) ≤ budget h a b P := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [firstSum,budget,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : 0 < j := (mem_Icc.mp hj).1
  have hz : 0 < j^h := pow_pos hj' _
  have hn : (b:ℝ) * |remainder h a b P j| = (numerator h a b P j : ℝ) := by
    rw [remainder,ite_eq_right hj'.ne',numerator,Nat.cast_natAbs,Int.cast_abs]
    push_cast
    rw [← abs_of_pos hb',← abs_mul,abs_of_pos hb']
    congr 1
    field_simp
  rw [← mul_div_assoc,hn,div_le_iff₀ (by positivity)]
  exact_mod_cast ceil_bound (numerator h a b P j) _ hz

theorem finite_check (hb : 0 < b)
    (test : 4 * budget h a b P < a * (h+1)^(h-1)) :
    4 * firstSum h (remainder h a b P) < (a:ℝ)/b * ((h:ℝ)+1)^(h-1) := by
  have ht : 4 * (budget h a b P:ℝ) < (a:ℝ) * ((h:ℝ)+1)^(h-1) := by exact_mod_cast test
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [div_mul_eq_mul_div,lt_div_iff₀ hb']
  linarith only [ht,budget_bound h a hb P]

theorem divisor_lower (h : ℕ) (hn : 0 < n) :
    n^(2*h-1) ≤ divisorSum h n :=
  single_le_sum (f := fun j => j^(2*h-1)) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self _ hn.ne')

theorem tail_of_budget (hh : 2 ≤ h) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 ≤ M) (hg : CoeffBound h (remainder h a b P) M)
    (hy : Approach h (remainder h a b P) M)
    (test : 4 * budget h a b P < a * (h+1)^(h-1)) (hn : h < n) :
    (a:ℝ) / b / 2 * (n:ℝ)^(2*h-1) ≤ P n := by
  have hc : (0:ℝ) < (a:ℝ)/b := by positivity
  refine tail_of_approach (P:=fun j => (P j:ℝ)) hh hm hg (by simp [remainder])
    hy hc (finite_check hb test) hn ?_
  have hn' : 0 < n := by omega
  have hσ : (n:ℝ)^(2*h-1) ≤ divisorSum h n := by exact_mod_cast divisor_lower h hn'
  rw [remainder,ite_eq_right hn'.ne']
  linarith only [mul_le_mul_of_nonneg_left hσ hc.le]

theorem lower_of_budget (hh : 2 ≤ h) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 ≤ M) (hg : CoeffBound h (remainder h a b P) M)
    (hy : Approach h (remainder h a b P) M)
    (test : 4 * budget h a b P < a * (h+1)^(h-1))
    (hη : η ≤ (a:ℝ) / b / 2)
    (low : ∀ j ∈ Icc m h, η * (j:ℝ)^(2*h-1) ≤ P j)
    (hn : m ≤ n) : η * (n:ℝ)^(2*h-1) ≤ P n := by
  rcases le_or_gt n h with hu|hu
  · exact low n (mem_Icc.mpr ⟨hn,hu⟩)
  · exact (mul_le_mul_of_nonneg_right hη (by positivity)).trans
      (tail_of_budget hh ha hb hm hg hy test hu)

theorem exists_lower (hh : 2 ≤ h) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 ≤ M) (hg : CoeffBound h (remainder h a b P) M)
    (hy : Approach h (remainder h a b P) M)
    (test : 4 * budget h a b P < a * (h+1)^(h-1))
    (hm₀ : 0 < m) (hmh : m ≤ h) (low : ∀ j ∈ Icc m h, 0 < P j) :
    ∃ η : ℝ, 0 < η ∧ ∀ n ≥ m, η * (n:ℝ)^(2*h-1) ≤ P n := by
  let z := fun j : ℕ => (P j:ℝ) / (j:ℝ)^(2*h-1)
  obtain ⟨i,hi,hi'⟩ := Finset.exists_min_image (Icc m h) z ⟨m,mem_Icc.mpr ⟨le_rfl,hmh⟩⟩
  have hi₀ : 0 < i := hm₀.trans_le (mem_Icc.mp hi).1
  have hiz : 0 < z i := div_pos (by exact_mod_cast low i hi) (by positivity)
  refine ⟨min ((a:ℝ)/b/2) (z i),lt_min (by positivity) hiz, fun n hn =>
    lower_of_budget hh ha hb hm hg hy test (min_le_left _ _) ?_ hn⟩
  intro j hj
  have hj₀ : 0 < j := hm₀.trans_le (mem_Icc.mp hj).1
  exact (le_div_iff₀ (by positivity : 0 < (j:ℝ)^(2*h-1))).mp
    ((min_le_right _ _).trans (hi' j hj))

#print axioms ceil_bound
#print axioms budget_bound
#print axioms finite_check
#print axioms divisor_lower
#print axioms tail_of_budget
#print axioms lower_of_budget
#print axioms exists_lower
end Sharpness.Cusp
