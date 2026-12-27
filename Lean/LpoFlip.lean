import LpoPhase

/-! The Fourier pairing identity evaluates the transform of a compact truncation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

theorem modulate (f : Space d → ℂ) (w v : Space d) :
    𝓕 (fun x => phase x w * f x) v = 𝓕 f (w+v) := by
  rw [phase_transform,phase_transform f]
  apply integral_congr_ae
  filter_upwards with x
  rw [phase_add,← mul_assoc,mul_comm (phase x v)]

theorem int_modulate (hi : Integrable f) (w : Space d) :
    Integrable (fun x => phase x w * f x) := by
  have h : Continuous (fun x : Space d => phase x w) := by unfold phase; fun_prop
  exact hi.norm.mono' (h.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (.of_forall fun x => by simp only [norm_mul,phase_norm,one_mul,le_refl])

open Real in
theorem multiply_transform (hi : Integrable f)
    (u : 𝓢(Space d,ℂ)) (hu : IsRadial (u : Space d → ℂ)) (w : Space d) :
    𝓕 (fun x => f x * u x) w = ∫ v, 𝓕 f (w+v) * 𝓕 u v := by
  let g := fun x => phase x w * f x
  have h : (∫ v, 𝓕 g v * 𝓕 u v) = ∫ x, g x * 𝓕 (𝓕 u) x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (Space d))
      continuous_fourierChar continuous_inner (int_modulate hi w) (𝓕 u).integrable
  rw [fourier_square hu] at h
  rw [phase_transform]
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · apply integral_congr_ae
    filter_upwards with x
    exact (mul_assoc (phase x w) (f x) (u x)).symm
  apply integral_congr_ae
  filter_upwards with v
  exact congrArg (· * 𝓕 u v) (modulate f w v)

#print axioms modulate
#print axioms int_modulate
#print axioms multiply_transform

end Sharpness.Packing.Extension
