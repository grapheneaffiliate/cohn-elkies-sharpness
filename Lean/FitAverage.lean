import FitLocalStrain

/-! Integral of the longitudinal displacement over the interior half ball. -/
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

def stepError (Y : State d P) (i : Ix) (v z : Space d) := |⟪V Y i z v,v⟫|

theorem step_int (Y : State d P) (i : Ix) (v : Space d) :
    IntegrableOn (stepError Y i v) (ball (0 : Space d) (1/2)) := by
  have hm : Measurable (stepError Y i v) := by
    have h₁ : Measurable (fun z => V Y i z v) := by
      have hY := Y.field_meas
      unfold V
      fun_prop
    exact (show Continuous (fun x : Space d => |⟪x,v⟫|) by fun_prop).measurable.comp h₁
  refine IntegrableOn.of_bound measure_ball_lt_top hm.aestronglyMeasurable
    (N i * 2 * ‖v‖) (.of_forall fun z => ?_)
  rw [stepError,Real.norm_eq_abs,abs_abs]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [V,norm_smul,Real.norm_eq_abs,abs_of_pos (Npos i)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Npos _).le
  linarith only [Y.field_bound (z+h i • v),Y.field_bound z]

def C₇ (d : ℕ) (P : Params) := vol d (1/2) * C₆ P + 1

theorem C₇pos (d : ℕ) (P : Params) : 0 < C₇ d P :=
  add_pos_of_nonneg_of_pos (mul_nonneg ENNReal.toReal_nonneg (C₆pos _).le) zero_lt_one

theorem step_average (hY : Long Y) (hh : h i ≤ 1/2) (hL : 12*P.r ≤ length Y i)
    (hl : 1 ≤ length Y i) (ht : 12*P.T ≤ length Y i) {ε : ℝ} (he : 0 < ε) (hv : ‖v‖ ≤ 1)
    (hb : Integrable (bill Y i)) (hI : Integrable (fun z => error Y i z v))
    (he' : (∫ z, error Y i z v) ≤ ε^2) :
    (∫ z in ball (0 : Space d) (1/2), stepError Y i v z) ≤
      C₇ d P * ε + (C₅ P d ε / P.η) * ∫ z, bill Y i z := by
  let S := ball (0 : Space d) (1/2)
  have h₀ : IntegrableOn (fun _ => C₆ P * ε) S := integrableOn_const measure_ball_lt_top.ne
  have h₁ := hb.const_mul (C₅ P d ε / P.η)
  have h₂ := hI.const_mul ε⁻¹
  have h := setIntegral_mono_on (step_int Y i v)
    ((h₀.add h₁.integrableOn).add h₂.integrableOn) measurableSet_ball
    (fun z hz => local_strain hY hh (by simpa using (mem_ball.mp hz).le) hL hl ht he hv)
  have hr := P.hr
  have hη := P.hη
  have hp := C₄pos P d
  have hu₁ := setIntegral_le_integral (s:=S) h₁ (.of_forall fun z =>
    mul_nonneg (by unfold C₅;positivity) (bill_nn _ _ z))
  have hu₂ := setIntegral_le_integral (s:=S) h₂ (.of_forall fun _ =>
    mul_nonneg (inv_nonneg.mpr he.le) (sq_nonneg _))
  conv_rhs at hu₁ => rw [integral_const_mul]
  conv_rhs at hu₂ => rw [integral_const_mul]
  have hu₃ : ε⁻¹ * (∫ z, error Y i z v) ≤ ε := by
    refine (mul_le_mul_of_nonneg_left he' (inv_nonneg.mpr he.le)).trans_eq ?_
    field_simp
  have h₁' : IntegrableOn (fun z => (C₅ P d ε / P.η) * bill Y i z) S := h₁.integrableOn
  have h₂' : IntegrableOn (fun z => ε⁻¹ * error Y i z v) S := h₂.integrableOn
  change _ ≤ ∫ z in S, C₆ P * ε + (C₅ P d ε / P.η) * bill Y i z + ε⁻¹ * error Y i z v at h
  have h₃ : IntegrableOn (fun z => C₆ P * ε + (C₅ P d ε / P.η) * bill Y i z) S := h₀.add h₁'
  rw [integral_add h₃ h₂',integral_add h₀ h₁',setIntegral_const,smul_eq_mul] at h
  unfold C₇ vol
  unfold S at h hu₁ hu₂
  rw [measureReal_def] at h
  linarith only [h,hu₁,hu₂,hu₃]

#print axioms step_average
end Tangent
end Sharpness.Packing.Rigid
