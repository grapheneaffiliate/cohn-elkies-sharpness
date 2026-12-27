import Sharpness.CEGaussian
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Polar integration for norms and Gaussian pairings. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Metric Set
open scoped SchwartzMap FourierTransform
noncomputable section
namespace Sharpness.Mellin
open Packing
variable {k : ℕ}

def area (k : ℕ) : ℝ :=
  (2*k:ℕ) * volume.real (ball (0:Space (2*k)) 1)

theorem area_pos (hk : 0 < k) : 0 < area k := by
  exact mul_pos (by positivity) (ENNReal.toReal_pos
    (measure_ball_pos volume (0:Space (2*k)) one_pos).ne' measure_ball_lt_top.ne)

theorem polar_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : 0 < k) (f : ℝ → F) :
    (∫ x : Space (2*k), f ‖x‖) =
    area k • ∫ r in Ioi (0:ℝ), r^(2*k-1:ℕ) • f r := by
  have : Nontrivial (Space (2*k)) := Module.finrank_pos_iff.mp
    (by simpa [Space] using (show 0 < 2*k by omega) : 0 < Module.finrank ℝ (Space (2*k)))
  rw [integral_fun_norm_addHaar volume f,area,← smul_assoc,← nsmul_eq_mul]
  simp [Space]

theorem polar_norm (hk : 0 < k) (g : 𝓢(Space (2*k), ℂ)) (e : Space (2*k)) (he : ‖e‖ = 1)
    (hr : Function.IsRadial (g : Space (2*k) → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ (∫ x, ‖g x‖) = C * (∫ r in Ioi (0:ℝ), r^(2*k-1:ℕ)*‖g (r • e)‖) ∧
    ∀ R : ℝ, (∫ x in ball (0 : Space (2*k)) R, ‖g x‖) =
      C * ∫ r in Ioo 0 R, r^(2*k-1:ℕ)*‖g (r • e)‖ := by
  have heq (x : Space (2*k)) : g (‖x‖ • e) = g x :=
    hr (by simp [norm_smul,he])
  refine ⟨area k,area_pos hk,?_,?_⟩
  · simpa only [heq,smul_eq_mul] using polar_integral hk (fun r => ‖g (r • e)‖)
  intro R
  rw [← integral_indicator measurableSet_ball]
  have h := polar_integral hk ((Iio R).indicator (fun r => ‖g (r • e)‖))
  simp only [indicator,mem_Iio,heq,smul_eq_mul] at h
  simp only [indicator,mem_ball,dist_zero_right]
  rw [h]
  congr 1
  rw [show Ioo 0 R = Ioi 0 ∩ Iio R by ext; simp,← setIntegral_indicator measurableSet_Iio]
  simp [indicator,mul_ite]

#print axioms polar_integral
#print axioms polar_norm
end Sharpness.Mellin
