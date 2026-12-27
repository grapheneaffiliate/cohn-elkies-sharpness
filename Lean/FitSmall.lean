import FitAverage

/-! Uniform disappearance of the longitudinal part of all unit-scale tangents. -/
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
variable (X : ℕ → State d P)

theorem small_steps (hr : Tendsto (fun n => (X n).R) atTop atTop)
    (hX : ∀ n, Long (X n)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in both, ∀ v : Space d, ‖v‖ ≤ 1 →
      (∫ z in ball (0 : Space d) (1/2), stepError (X i.2) i v z) < ε := by
  have hc := C₇pos d P
  let a := ε/(2*C₇ d P)
  have ha : 0 < a := by unfold a;positivity
  have hea : C₇ d P * a = ε/2 := by unfold a;field_simp
  have h₀ := (bill_limit X hr).const_mul (C₅ P d a / P.η)
  rw [mul_zero] at h₀
  have hL := growing X hr
  filter_upwards [h₀.eventually (gt_mem_nhds (half_pos he)),bill_int X hr,
    hzero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hL.eventually (eventually_ge_atTop (12*P.r)),hL.eventually (eventually_ge_atTop (1:ℝ)),
    hL.eventually (eventually_ge_atTop (12*P.T)),uniform X hr 1 ha]
      with i h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro v hv
  obtain ⟨hi,hv'⟩ := err_int X i v
  refine (step_average (hX _) h₃.le h₄ h₅ h₆ ha hv h₂ hi
    (hv'.trans_le (pow_le_pow_left₀ (norm_nonneg _) (h₇ v hv).le 2))).trans_lt ?_
  linarith only [hea,h₁]

#print axioms small_steps
end Tangent
end Sharpness.Packing.Rigid
