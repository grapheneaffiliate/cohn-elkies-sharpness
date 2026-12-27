import Sharpness.CESpectralTail

/-! Unweighted Fourier discrepancy on compact sets with a positive spectral lower bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric MeasureTheory
open scoped FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ}

def rawSpectral (s : Finset (Space d)) (R : ℝ) (w : Space d) : ℝ :=
  ‖(∑ x ∈ s, phase w x) - (∫ x in ball (0:Space d) R, phase w x)‖^2

theorem raw_spectral_continuous (s : Finset (Space d)) (R : ℝ) :
    Continuous (rawSpectral s R) := by
  have hc (x : Space d) : Continuous (fun w => phase w x) := by unfold phase; fun_prop
  have hsum : Continuous (fun w => ∑ x ∈ s, phase w x) :=
    continuous_finsetSum _ (fun x _ => hc x)
  have hi : Continuous (fun w => ∫ x in ball (0:Space d) R, phase w x) := by
    refine continuous_of_dominated (F:=phase) (bound:=fun _ => 1) ?_ ?_
      (integrableOn_const measure_ball_lt_top.ne) (.of_forall hc)
    · intro w
      apply Continuous.aestronglyMeasurable
      unfold phase
      fun_prop
    · exact fun w => .of_forall fun x => by simp [phase,Complex.norm_exp]
  exact (hsum.sub hi).norm.pow 2

theorem raw_spectral_le {f : 𝓢(Space d, ℂ)} {r b : ℝ} (hf : Feasible f r) (hb : 0 < b)
    (s : Finset (Space d)) (R : ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (h : ∀ w ∈ K, b ≤ (𝓕 f w).re) :
    IntegrableOn (rawSpectral s R) K ∧
      b * (∫ w in K, rawSpectral s R w) ≤ ∫ w, spectralIntegrand f s (ball 0 R) 1 w := by
  have hi : IntegrableOn (rawSpectral s R) K :=
    (raw_spectral_continuous s R).continuousOn.integrableOn_compact hK
  have hs := spectral_integrable d r hf s (ball 0 R) measurableSet_ball measure_ball_lt_top.ne 1
  refine ⟨hi,?_⟩
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:=K) hs
    (.of_forall (spectral_integrand_nonneg d r hf s _ 1)))
  refine setIntegral_mono_on (hi.const_mul b) hs.integrableOn hK.measurableSet ?_
  intro w hw
  simp only [rawSpectral,spectralIntegrand,Complex.ofReal_one,one_mul]
  exact mul_le_mul (h w hw) le_rfl (sq_nonneg _) (hb.le.trans (h w hw))

#print axioms raw_spectral_continuous
#print axioms raw_spectral_le
end Sharpness.Packing
