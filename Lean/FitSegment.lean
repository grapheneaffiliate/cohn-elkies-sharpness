import FitSmall

/-! Compare a macroscopic segment with its subdivided translates. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent
variable {Y : State d P} {i : Ix} {u v : Space d}

theorem shift_positive {f : Space d → ℝ} (hf : IntegrableOn f (ball 0 R))
    (hn : ∀ z, 0 ≤ f z) (hu : L + ‖u‖ ≤ R) :
    IntegrableOn (fun z => f (z+u)) (ball (0 : Space d) L) ∧
      (∫ z in ball (0 : Space d) L, f (z+u)) ≤ ∫ z in ball (0 : Space d) R, f z := by
  let g := (ball (0 : Space d) R).indicator f
  have hi : Integrable g := hf.integrable_indicator measurableSet_ball
  have he (z : Space d) (hz : z ∈ ball (0 : Space d) L) : f (z+u) = g (z+u) := by
    rw [mem_ball,dist_zero_right] at hz
    have h : z+u ∈ ball (0 : Space d) R := by
      rw [mem_ball,dist_zero_right]
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact (Set.indicator_of_mem h f).symm
  have hh := hi.comp_add_right u
  have ht : ∀ᵐ z ∂volume.restrict (ball (0 : Space d) L), f (z+u) = g (z+u) :=
    (ae_restrict_mem measurableSet_ball).mono he
  refine ⟨hh.integrableOn.congr (EventuallyEq.symm ht),?_⟩
  rw [integral_congr_ae ht]
  have hn' : 0 ≤ᵐ[volume] fun z => g (z+u) :=
    .of_forall fun z => Set.indicator_nonneg (fun x _ => hn x) _
  refine (setIntegral_le_integral hh hn').trans_eq ?_
  rw [integral_add_right_eq_self g u]
  exact integral_indicator measurableSet_ball

def drift (Y : State d P) (v u z : Space d) :=
  |⟪Y.field (z+u) - Y.field z,v⟫|

theorem drift_meas (Y : State d P) (v u : Space d) : Measurable (drift Y v u) := by
  have hY := Y.field_meas
  have hm : Measurable (fun z => Y.field (z+u) - Y.field z) := by fun_prop
  exact (show Continuous (fun x : Space d => |⟪x,v⟫|) by fun_prop).measurable.comp hm

theorem drift_bound (Y : State d P) (v u z : Space d) : drift Y v u z ≤ 2*‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_sub_le _ _).trans (by linarith only [Y.field_bound (z+u),Y.field_bound z]))
      (norm_nonneg _))

theorem drift_int (Y : State d P) (v u : Space d) (R : ℝ) :
    IntegrableOn (drift Y v u) (ball (0 : Space d) R) := by
  refine IntegrableOn.of_bound measure_ball_lt_top
    (drift_meas Y v u).aestronglyMeasurable (2*‖v‖) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ drift Y v u z from abs_nonneg _)]
  exact drift_bound _ _ _ _

theorem drift_add (Y : State d P) (v u w z : Space d) :
    drift Y v (u+w) z ≤ drift Y v u z + drift Y v w (z+u) := by
  rw [add_comm (drift Y v u z)]
  unfold drift
  rw [← add_assoc,inner_sub_left,inner_sub_left,inner_sub_left]
  exact abs_sub_le _ ⟪Y.field (z+u),v⟫ _

theorem step_drift (Y : State d P) (i : Ix) (v z : Space d) :
    stepError Y i v z = N i * drift Y v (h i • v) z := by
  rw [stepError,V,real_inner_smul_left,abs_mul,abs_of_pos (Npos i),drift]

#print axioms shift_positive
#print axioms step_drift
end Tangent
end Sharpness.Packing.Rigid
