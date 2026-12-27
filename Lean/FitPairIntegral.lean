import FitMacro

/-! Integrate the segment estimates over the two variables. -/
set_option autoImplicit false
set_option maxHeartbeats 120000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace RigidPair
open Tangent
variable {Y : State d P} {v u : Space d} {a b t ε : ℝ}

def smallBall (d : ℕ) := ball (0 : Space d) (1/4)

def avg (Y : State d P) (z : Space d) := ∫ v in smallBall d, drift Y v v z

theorem avg_nn (Y : State d P) (z : Space d) : 0 ≤ avg Y z :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem mesh_meas (Y : State d P) :
    Measurable (fun q : Space d × Space d => drift Y q.2 q.2 q.1) := by
  have hY := Y.field_meas
  have hm : Measurable (fun z : Space d × Space d =>
      (Y.field (z.1+z.2) - Y.field z.1,z.2)) := by fun_prop
  have hc : Continuous (fun z : Space d × Space d => |⟪z.1,z.2⟫|) := by fun_prop
  simpa only [Function.comp_def,drift] using hc.measurable.comp hm

theorem drift_slice (Y : State d P) (z : Space d) :
    IntegrableOn (fun v => drift Y v v z) (smallBall d) := by
  have hm : Measurable (fun v => drift Y v v z) := by
    have he : Measurable (fun v : Space d => (z,v)) := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (mesh_meas Y).comp he
  refine IntegrableOn.of_bound measure_ball_lt_top hm.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (smallBall d) from measurableSet_ball)]
    with v hv
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ drift Y v v z from abs_nonneg _)]
  have hh := mem_ball.mp hv
  rw [dist_zero_right] at hh
  exact (drift_bound _ _ _ _).trans (by linarith)

theorem prod_int (Y : State d P) :
    Integrable (fun q : Space d × Space d => drift Y q.2 q.2 q.1)
      ((volume.restrict (smallBall d)).prod (volume.restrict (smallBall d))) := by
  let μ := (volume : Measure (Space d)).restrict (smallBall d)
  have hv : μ Set.univ < ⊤ := by simp only [μ,Measure.restrict_apply_univ]; exact measure_ball_lt_top
  have : IsFiniteMeasure μ := ⟨hv⟩
  have h₀ : ∀ᵐ q : Space d × Space d ∂(μ.prod μ), q.2 ∈ smallBall d :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem
      (show MeasurableSet (smallBall d) from measurableSet_ball))
  refine (integrable_const (μ:=μ.prod μ) (1:ℝ)).mono' (mesh_meas Y).aestronglyMeasurable ?_
  filter_upwards [h₀] with q hq
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ drift Y q.2 q.2 q.1 from abs_nonneg _)]
  have hh := mem_ball.mp hq
  rw [dist_zero_right] at hh
  exact (drift_bound _ _ _ _).trans (by linarith)

theorem avg_int (Y : State d P) : IntegrableOn (avg Y) (smallBall d) :=
  (prod_int Y).integral_prod_left

theorem avg_bound (h : ∀ v : Space d, ‖v‖ ≤ 1/4 → segment Y v < ε) :
    (∫ z in smallBall d, avg Y z) ≤ vol d (1/4) * ε := by
  have hh : IntegrableOn (segment Y) (smallBall d) := (prod_int Y).integral_prod_right
  have hb := setIntegral_mono_on hh
    (integrableOn_const (C:=ε) measure_ball_lt_top.ne) measurableSet_ball
    (fun v hv => (h v (by simpa using (mem_ball.mp hv).le)).le)
  have he : (∫ z in smallBall d, avg Y z) = ∫ v in smallBall d, segment Y v :=
    integral_integral_swap (f:=fun z v => drift Y v v z) (prod_int Y)
  rw [setIntegral_const,smul_eq_mul] at hb
  exact he.trans_le hb

#print axioms avg_bound
end RigidPair
end Sharpness.Packing.Rigid
