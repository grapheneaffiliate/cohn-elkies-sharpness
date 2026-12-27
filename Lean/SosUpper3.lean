import SosTriple3
import SosLink3
import SosCost
import LowExact
import Sharpness.CEFixedScale

/-! Both sides of the strict density gap in dimension 3. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
namespace Sharpness.Packing.CdLS.D3

theorem q_zero : 0 < ent q 0 := by decide +kernel

theorem rule : Rule 3 A B p q Y :=
  of_checks bounds q_zero spec_check dual_check far_check valid sign exp_check link_check

theorem cost : A * obj p Y * 10000001 * 10^6 < S * 6 * mass q * 10000000 * 770271 := by
  decide +kernel

theorem upper : LowRanks.ballVolume 3 * (density 3 2).toReal < 770271 / 10^6 :=
  cost_three rule (by decide +kernel) cost

theorem strict_two : (density 3 2).toReal < LP 3 2 :=
  LowRanks.three _ _ Li.lower_three upper.le

theorem strict (r : ℝ) (hr : 0 < r) :
    density 3 r < ENNReal.ofReal (LP 3 r) := by
  refine lt_of_le_of_ne (cohn_elkies _ (by decide) _ hr) ?_
  intro he
  have h := equality_scale _ r 2 hr (by norm_num) he
  have hl : 0 < LP 3 2 := lt_of_le_of_lt ENNReal.toReal_nonneg strict_two
  have hc := strict_two
  rw [h,ENNReal.toReal_ofReal hl.le] at hc
  exact (lt_irrefl _) hc

#print axioms rule
#print axioms upper
#print axioms strict_two
#print axioms strict
end Sharpness.Packing.CdLS.D3
