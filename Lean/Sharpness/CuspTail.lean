import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Scalar reduction for a modular coefficient tail

For a coefficient bound at weight 2h, only the first h coefficients, the
coefficient of the Eisenstein term and a scalar inequality for the norm
are needed to deduce a uniform positive lower bound beyond h.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Sharpness.Cusp
open scoped Real
open Finset

variable {h n : ℕ} {M c : ℝ} {g P : ℕ → ℝ}

/-- The normalized absolute coefficient sum at the first h indices. -/
def firstSum (h : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Icc 1 h, |g j| / (j:ℝ)^h

/-- The coefficient estimate obtained by optimizing in the height. -/
def CoeffBound (h : ℕ) (g : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → |g n| ≤ M * (2*π*Real.exp 1*(n:ℝ)/h)^h

def MassBound (h : ℕ) (g : ℕ → ℝ) (M : ℝ) : Prop :=
  M ≤ (∑ j ∈ Icc 1 h, |g j| * ((h:ℝ)/(2*π*Real.exp 1*j))^h) + M/2

theorem coefficient (hh : 2 ≤ h) (hg : CoeffBound h g M) (hm : MassBound h g M)
    (hn : 0 < n) : |g n| ≤ 2 * (n:ℝ)^h * firstSum h g := by
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hi : M ≤ 2 * ∑ j ∈ Icc 1 h, |g j| * ((h:ℝ)/(2*π*Real.exp 1*j))^h := by
    unfold MassBound at hm
    linarith only [hm]
  refine (hg n hn).trans ((mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ (2*π*Real.exp 1*(n:ℝ)/h)^h)).trans_eq ?_)
  rw [firstSum,mul_assoc,sum_mul,mul_assoc (2:ℝ) ((n:ℝ)^h)]
  apply congrArg (2 * ·)
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : (0:ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  rw [mul_assoc,← mul_pow]
  have hc : ((h:ℝ)/(2*π*Real.exp 1*j))*(2*π*Real.exp 1*n/h) = (n:ℝ) / j := by
    field_simp
  rw [hc,div_pow]
  ring

theorem tail_of_prefix (hh : 2 ≤ h) (hc : 0 < c)
    (check : 4 * firstSum h g < c * ((h:ℝ)+1)^(h-1)) (hn : h < n)
    (hcoef : |g n| ≤ 2 * (n:ℝ)^h * firstSum h g)
    (hP : c * (n:ℝ)^(2*h-1) + g n ≤ P n) :
    c/2 * (n:ℝ)^(2*h-1) < P n := by
  have hn' : (h:ℝ)+1 ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs := check.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hn' (h-1)) hc.le)
  have hb := mul_lt_mul_of_pos_left hs (pow_pos hp h)
  have hpw : (n:ℝ)^(2*h-1) = (n:ℝ)^h * (n:ℝ)^(h-1) := by
    rw [← pow_add,show h+(h-1)=2*h-1 by omega]
  rw [hpw] at hP ⊢
  linarith only [hb,hP,hcoef,neg_le_abs (g n)]

theorem tail (hh : 2 ≤ h) (hc : 0 < c) (hg : CoeffBound h g M)
    (hm : MassBound h g M) (check : 4 * firstSum h g < c * ((h:ℝ)+1)^(h-1))
    (hn : h < n) (hP : c * (n:ℝ)^(2*h-1) + g n ≤ P n) :
    c/2 * (n:ℝ)^(2*h-1) ≤ P n :=
  (tail_of_prefix hh hc check hn (coefficient hh hg hm (by omega)) hP).le

#print axioms coefficient
#print axioms tail_of_prefix
#print axioms tail
end Sharpness.Cusp
