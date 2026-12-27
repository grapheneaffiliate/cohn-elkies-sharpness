import SosTriple4
import SosLink4
import SosCost
import LowExact
import Sharpness.CEFixedScale

/-! Both sides of the strict density gap in dimension 4. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
namespace Sharpness.Packing.CdLS.D4

theorem q_zero : 0 < ent q 0 := by decide +kernel

theorem rule : Rule 4 A B p q Y :=
  of_checks bounds q_zero spec_check dual_check far_check valid sign exp_check link_check

theorem cost : A^2 * obj p Y * 10^6 < S^2 * 32 * mass q * 636108 := by
  decide +kernel

theorem upper : LowRanks.ballVolume 4 * (density 4 2).toReal < 636108 / 10^6 :=
  cost_four rule cost

theorem strict_two : (density 4 2).toReal < LP 4 2 :=
  LowRanks.four _ _ Li.lower_four upper.le

theorem strict (r : ℝ) (hr : 0 < r) :
    density 4 r < ENNReal.ofReal (LP 4 r) := by
  refine lt_of_le_of_ne (cohn_elkies _ (by decide) _ hr) ?_
  intro he
  have h := equality_scale _ r 2 hr (by norm_num) he
  have hl : 0 < LP 4 2 := lt_of_le_of_lt ENNReal.toReal_nonneg strict_two
  have hc := strict_two
  rw [h,ENNReal.toReal_ofReal hl.le] at hc
  exact (lt_irrefl _) hc

#print axioms rule
#print axioms upper
#print axioms strict_two
#print axioms strict
end Sharpness.Packing.CdLS.D4
