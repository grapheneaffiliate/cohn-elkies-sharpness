import HorMask

/-! Plancherel for the translated finite sum minus the matching volume background. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

variable {φ : 𝓢(Space d,ℂ)}
open scoped ComplexConjugate

def discrepancy (φ : 𝓢(Space d,ℂ)) (s : Finset (Space d)) (R : ℝ) (y : Space d) : ℂ :=
  (∑ x ∈ s, ft φ (x-y)) - (∫ x in ball (0:Space d) R, ft φ (x-y))

theorem phase_integrable (φ : 𝓢(Space d,ℂ)) (x : Space d) :
    Integrable (fun w => phase w x * φ w) := by
  refine (φ.integrable (μ:=volume)).mono ((phase_smooth x).continuous.mul
    φ.continuous).aestronglyMeasurable ?_
  exact Eventually.of_forall fun w => by rw [norm_mul,phase_unit,one_mul]

theorem product_phase (φ : 𝓢(Space d,ℂ)) (R : ℝ) (y : Space d) :
    Integrable (Function.uncurry (fun w x => phase w (x-y) * φ w))
      (volume.prod (volume.restrict (ball (0:Space d) R))) := by
  let : IsFiniteMeasure (volume.restrict (ball (0:Space d) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine ((φ.integrable (μ:=volume)).comp_fst _).mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold Function.uncurry phase
    fun_prop
  exact Eventually.of_forall fun z => by
    change ‖phase z.1 (z.2-y) * φ z.1‖ ≤ ‖φ z.1‖
    rw [norm_mul,phase_unit,one_mul]

theorem transform_mask (hc : HasCompactSupport φ) (s : Finset (Space d)) (R : ℝ) (y : Space d) :
    (𝓕⁻ (mask hc s R)) y = discrepancy φ s R y := by
  have h := product_phase φ R y
  have hi (x : Space d) (_ : x ∈ s) := phase_integrable φ (x-y)
  have h' : Integrable (fun w => ∫ x in ball (0:Space d) R, phase w (x-y) * φ w) :=
    h.integral_prod_left
  unfold discrepancy
  simp only [ft_integral]
  rw [← integral_finsetSum _ hi,← integral_integral_swap (f:=fun w x => phase w (x-y)*φ w) h,
    ← integral_sub (integrable_finsetSum _ hi) h',
    SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,Real.fourier_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  change phase w (-y) * mask hc s R w = _
  simp only [mask_eval,diff,bg,sub_eq_add_neg,phase_add_right,← Finset.sum_mul,
    integral_mul_const]
  ring

theorem mask_energy (hc : HasCompactSupport φ) (s : Finset (Space d)) (R : ℝ) :
    Integrable (fun y => ‖discrepancy φ s R y‖^2) ∧
    (∫ y, ‖discrepancy φ s R y‖^2) = ∫ w, ‖mask hc s R w‖^2 := by
  simp_rw [← transform_mask hc s R]
  exact ⟨int_sq _,SchwartzMap.integral_norm_sq_fourierInv _⟩

#print axioms mask_energy
end Sharpness.Packing.Horizon
