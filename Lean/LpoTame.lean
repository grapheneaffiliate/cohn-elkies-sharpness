import LpoAction
import LpoAverage

/-! Averaging preserves both signs, the sign radius, the origin value and the integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

theorem im_mean {G : Type} [MeasurableSpace G] (μ : Measure G) {F : G → ℂ}
    (h : ∀ g, (F g).im = 0) : (∫ g, F g ∂μ).im = 0 := by
  by_cases hi : Integrable F μ
  · refine (integral_im hi).symm.trans ?_
    exact integral_eq_zero_of_ae (.of_forall h)
  rw [integral_undef hi,Complex.zero_im]

theorem re_mean {G : Type} [MeasurableSpace G] (μ : Measure G) {F : G → ℂ}
    (h : ∀ g, 0 ≤ (F g).re) : 0 ≤ (∫ g, F g ∂μ).re := by
  by_cases hi : Integrable F μ
  · exact (integral_nonneg h).trans_eq (integral_re hi)
  rw [integral_undef hi,Complex.zero_re]

theorem mean_test (hf : Test r f) (ho : Outside R f) :
    Test r (average (uniform d) act f) := by
  have hc := mean_continuous (uniform d) act joint_act hf.cont
  have he := mean_transform (uniform d) act joint_act hf.cont ho
  refine ⟨hc,hc.integrable_of_hasCompactSupport (ho.average (uniform d) act).compact,?_,?_,?_,?_,?_⟩
  · exact fun x => im_mean _ (fun g => hf.real _)
  · intro w
    rw [he]
    exact im_mean _ (fun g => hf.spectrum _)
  · rw [he,average_zero]
    exact hf.pos
  · intro w
    rw [he]
    exact re_mean _ (fun g => hf.nonneg _)
  intro x hx
  have hi := mean_orbit (uniform d) act joint_act hf.cont x
  unfold average
  refine le_trans (integral_re hi).symm.le ?_
  apply integral_nonpos
  intro g
  exact hf.tail _ (by rwa [LinearIsometryEquiv.norm_map])

#print axioms im_mean
#print axioms re_mean
#print axioms mean_test

end Sharpness.Packing.Extension
