import Sharpness.CESaturated

/-! A nonzero value at the origin and exponential growth preclude
quadratically spaced disks with a cubic number of distinct zeros. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Sharpness.Packing

theorem cubic_growth {L C D : ℝ} (hL : 0 < L) (hC : 0 < C) (hD : 0 < D) :
    ∃ n : ℕ, 0 < n ∧ C * Real.exp (D * (n:ℝ)^2) < L * 2^(n^3) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n,h⟩ := exists_nat_gt ((|Real.log C - Real.log L| + D)/Real.log 2)
  have hh := (div_lt_iff₀ ht).mp h
  have hn : 0 < (n:ℝ) := by exact lt_trans (by positivity) h
  have hn' : 0 < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hsq : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ hn1
  have ha := (le_abs_self (Real.log C - Real.log L)).trans
    (le_mul_of_one_le_right (abs_nonneg _) hsq)
  have hc := mul_lt_mul_of_pos_right hh (by positivity : 0 < (n:ℝ)^2)
  refine ⟨n,hn',(Real.log_lt_log_iff (by positivity) (by positivity)).mp ?_⟩
  rw [Real.log_mul hC.ne' (by positivity), Real.log_mul hL.ne' (by positivity),
    Real.log_exp, Real.log_pow,Nat.cast_pow]
  linarith only [ha,hc]

theorem cubic_witness : (2:ℝ) * Real.exp 0 < 1 * 2^((2:ℕ)^3) := by norm_num
theorem cubic_zero_control : ¬ ∃ n : ℕ, (1:ℝ) * Real.exp ((n:ℝ)^2) < 0 * 2^(n^3) := by
  rintro ⟨n,h⟩
  rw [zero_mul] at h
  exact (by positivity : (0:ℝ) ≤ 1 * Real.exp ((n:ℝ)^2)).not_gt h

#print axioms cubic_growth
#print axioms cubic_witness
#print axioms cubic_zero_control
end Sharpness.Packing
