import StbBasis
import StbAction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Finite-volume averages, with their exact mass and integration formula. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

def uniformBall (d : ℕ) {R : ℝ} (hR : 0 < R) : ProbabilityMeasure (Space d) :=
  ⟨(volume (ball (0 : Space d) R))⁻¹ • volume.restrict (ball 0 R),by
    constructor
    rw [smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
      ENNReal.inv_mul_cancel (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne]⟩

def law (U : Config d r) {R : ℝ} (hR : 0 < R) : ProbabilityMeasure (Config d r) :=
  (uniformBall d hR).map (fun x => shift x U)

theorem law_eval (U : Config d r) (hR : 0 < R) {E : Set (Config d r)}
    (he : MeasurableSet E) :
    (law U hR : Measure (Config d r)) E =
    (volume (ball (0 : Space d) R))⁻¹ *
      volume ({x | shift x U ∈ E} ∩ ball 0 R) := by
  unfold law
  rw [ProbabilityMeasure.map_apply' _ (orbit_continuous U).measurable.aemeasurable he]
  change ((volume (ball (0 : Space d) R))⁻¹ •
    (volume.restrict (ball 0 R) : Measure (Space d))) _ = _
  rw [smul_apply,Measure.restrict_apply ((orbit_continuous U).measurable he)]
  rfl

theorem law_integral (U : Config d r) (hR : 0 < R)
    {F : Config d r → ℝ} (hc : Continuous F) :
    (∫ V, F V ∂(law U hR : Measure (Config d r))) =
      (∫ x in ball (0 : Space d) R, F (shift x U)) / vol d R := by
  unfold law
  rw [ProbabilityMeasure.toMeasure_map,integral_map
    (orbit_continuous U).measurable.aemeasurable hc.aestronglyMeasurable]
  unfold uniformBall
  change (∫ x, F (shift x U) ∂(volume (ball (0 : Space d) R))⁻¹ •
    (volume.restrict (ball 0 R) : Measure (Space d))) = _
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,mul_comm,div_eq_mul_inv]
  rfl

theorem regular_law [Fact (0 < r)] (μ : Measure (Config d r)) [IsFiniteMeasure μ] :
    μ.Regular := inferInstance

theorem has_outer [Fact (0 < r)] : HasOuterApproxClosed (Config d r) := inferInstance

#print axioms law_eval
#print axioms law_integral
#print axioms regular_law
#print axioms has_outer
end Sharpness.Packing.Stability
