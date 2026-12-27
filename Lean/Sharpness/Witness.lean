import Sharpness.Moments

/-! A nonzero point mass with different coordinates, at every cutoff. -/
set_option autoImplicit false

open MeasureTheory
namespace Sharpness

noncomputable def atom : Measure ℝ := Measure.dirac 0

theorem forward_rows : Rows atom (fun _ => 1) (fun _ => 2) 1 2 (1/8) (12 * Real.exp 2) := by
  intro n
  simp only [atom, integral_dirac, mixed]
  have h := cutoff_nonneg 1 n 1
  have hh := Real.exp_pos 2
  constructor <;> linarith

theorem reverse_rows : Rows atom (fun _ => 2) (fun _ => 1) 1 2 (1/8) (12 * Real.exp 2) := by
  intro n
  simp only [atom, integral_dirac, mixed]
  have h := cutoff_nonneg 1 n 2
  have hb : cutoff 1 n 2 ≤ Real.exp 2 := by
    dsimp [cutoff]
    rw [one_mul]
    exact min_le_left _ _
  constructor <;> linarith

theorem atom_witness :
    Integrable (fun _ => Real.exp (1 * 1)) atom ∧
    Integrable (fun _ => Real.exp (1 * 2)) atom := by
  have : IsFiniteMeasure atom := by unfold atom; infer_instance
  exact exponential_integrability
    (U := fun _ => 1) (W := fun _ => 2)
    measurable_const measurable_const (fun _ => zero_le_one) (fun _ => by norm_num)
    (integrable_const _) (integrable_const _)
    zero_lt_one (by norm_num) (by norm_num) forward_rows reverse_rows

/-- The reverse row has a nonzero error even at cutoff height one. -/
theorem zero_error_rejected : ¬ Rows atom (fun _ => 2) (fun _ => 1) 1 2 (1/8) 0 := by
  intro h
  have he := (h 0).1
  have hmin : cutoff 1 0 2 = 1 := by
    simp only [cutoff, one_mul, Nat.cast_zero, zero_add]
    exact min_eq_right (Real.one_le_exp (by norm_num))
  simp only [atom, integral_dirac, mixed, hmin] at he
  norm_num at he

end Sharpness

#print axioms Sharpness.forward_rows
#print axioms Sharpness.reverse_rows
#print axioms Sharpness.atom_witness
#print axioms Sharpness.zero_error_rejected
