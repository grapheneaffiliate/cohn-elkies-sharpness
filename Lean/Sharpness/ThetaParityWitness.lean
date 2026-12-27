import Sharpness.ThetaParity

/-! A nonempty binomial example and a failure when the odd series has a constant term. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Sharpness.ThetaParity
open Finset PowerSeries ThetaBound Packing.Asym
local notation "S" => PowerSeries ℝ

theorem example_rows (h : ℕ) : ShellRows h (rows h 1 X) := by
  apply shell_rows
  · simpa using nonneg_nat 1
  · intro j
    rw [coeff_X]
    split <;> norm_num
  · intro j
    rw [coeff_one,ite_eq_right (by omega)]
  · intro j
    rw [coeff_X,ite_eq_right (by omega)]

theorem example_lift : EvenLift ((1:S)^2+3*X^2) (1+3*X) := by
  constructor
  · intro j
    rw [one_pow,map_add,map_add,coeff_ofNat_mul,coeff_ofNat_mul,
      coeff_one,coeff_one,coeff_X_pow,coeff_X]
    simp
  · intro j
    rw [one_pow,map_add,coeff_ofNat_mul,coeff_one,coeff_X_pow,
      ite_eq_right (by omega),ite_eq_right (by omega)]
    norm_num

theorem example_value : evaluate 4 (rows 4 1 X) (E 2) 2 = 6 := by
  change evaluate (2*2) (rows (2*2) 1 X) (E 2) (2*1) = 6
  rw [evaluate_lift example_lift 2 1,sq,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ,coeff_one,coeff_X]

theorem example_rejected : ¬ ShellRows 4 (rows 4 1 1) := by
  intro h
  have hz := h.low 1 (by decide) 0 (by decide)
  norm_num [rows,coeff_one] at hz

#print axioms example_rows
#print axioms example_lift
#print axioms example_value
#print axioms example_rejected

end Sharpness.ThetaParity
