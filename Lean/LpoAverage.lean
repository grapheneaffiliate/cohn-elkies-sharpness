import LpoTest
import LpoPhase

/-! Averaging a compactly supported function commutes with the Fourier transform. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (e : G → Space d ≃ₗᵢ[ℝ] Space d)
    (he : Continuous (fun q : G × Space d => e q.1 q.2))

def average (f : Space d → ℂ) (x : Space d) := ∫ g, f (e g x) ∂μ

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem average_zero (f : Space d → ℂ) : average μ e f 0 = f 0 := by
  unfold average
  have h : (fun g => f (e g 0)) = (fun _ : G => f 0) := by
    funext g
    rw [map_zero]
  rw [h,integral_const, probReal_univ,one_smul]

omit [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
     [IsProbabilityMeasure μ] in
theorem Outside.average (h : Outside R f) : Outside R (average μ e f) := by
  intro x hx
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun g =>
    h (e g x) (by rwa [LinearIsometryEquiv.norm_map]))

include he

omit [SecondCountableTopology G] in
theorem mean_continuous (hf : Continuous f) : Continuous (average μ e f) := by
  have hc : Continuous (uncurry (fun x : Space d => fun g : G => f (e g x))) :=
    hf.comp (he.comp continuous_swap)
  simpa only [Measure.restrict_univ] using!
    (continuous_parametric_integral_of_continuous (μ:=μ) hc isCompact_univ)

omit [SecondCountableTopology G] in
theorem mean_orbit (hf : Continuous f) (x : Space d) :
    Integrable (fun g : G => f (e g x)) μ := by
  have hx : Continuous (fun g : G => e g x) := he.comp (continuous_id.prodMk continuous_const)
  exact (hf.comp hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_transform [T2Space G] (hf : Continuous f) (ho : Outside R f) (w : Space d) :
    𝓕 (average μ e f) w = average μ e (𝓕 f) w := by
  let a (x : Space d) := phase x w
  let F (x : Space d) (g : G) := a x * f (e g x)
  have hc : Continuous (uncurry F) := by
    have ha : Continuous a := by unfold a phase; fun_prop
    exact (ha.comp continuous_fst).mul (hf.comp (he.comp continuous_swap))
  have hs : HasCompactSupport (uncurry F) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Space d) R).prod (isCompact_univ (X:=G)))
    rintro ⟨x,g⟩ hx
    refine ⟨?_,Set.mem_univ _⟩
    rw [mem_closedBall, dist_zero_right]
    apply le_of_not_gt
    intro h
    have hx' : f (e g x) = 0 := ho _ (by rw [LinearIsometryEquiv.norm_map];exact h.le)
    exact hx (show a x * f (e g x) = 0 by rw [hx',mul_zero])
  have hi : Integrable (uncurry F) (volume.prod μ) := hc.integrable_of_hasCompactSupport hs
  calc
    _ = ∫ x, ∫ g, F x g ∂μ := by
      rw [phase_transform]
      apply integral_congr_ae
      filter_upwards with x
      change a x * (∫ g, f (e g x) ∂μ) = ∫ g, a x * f (e g x) ∂μ
      rw [integral_const_mul]
    _ = ∫ g, ∫ x, F x g ∂volume ∂μ := integral_integral_swap hi
    _ = _ := by
      unfold average
      apply integral_congr_ae
      filter_upwards with g
      rw [← Real.fourier_comp_linearIsometry,phase_transform]
      rfl

#print axioms Outside.average
#print axioms average_zero
#print axioms mean_continuous
#print axioms mean_orbit
#print axioms mean_transform

end Sharpness.Packing.Extension
