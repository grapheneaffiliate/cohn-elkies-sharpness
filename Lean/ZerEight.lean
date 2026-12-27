import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IntegralA
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.IneqA
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceA.Basic
import SpherePacking.Dim8.MagicFunction.g.CohnElkies.LaplaceB.Basic
import Sharpness.CEExamples

/-! Strict negativity of the real Laplace integral and the exact physical zero set beyond contact in dimension eight. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Strict
open scoped SchwartzMap FourierTransform
open MagicFunction.g.CohnElkies MagicFunction.g.CohnElkies.IntegralReps
variable {d : ℕ} {x y u : ℝ}


theorem kernel_integrable (hu : 2 < u) :
    IntegrableOn (fun t : ℝ => A t * Real.exp (-π*u*t)) (Set.Ioi 0) := by
  have ha := aLaplaceIntegral_convergent hu
  have hb := bLaplaceIntegral_convergent hu
  unfold IntegrableOn at ha hb ⊢
  have hc := ha.re.neg.sub (hb.re.const_mul (36 / π^2))
  convert hc using 1
  funext t
  change _ = -(aLaplaceIntegrand u t).re - 36 / π^2 * (bLaplaceIntegrand u t).re
  simp only [A,aLaplaceIntegrand,bLaplaceIntegrand,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem kernel_neg (hu : 2 < u) :
    (∫ t in Set.Ioi (0:ℝ), A t * Real.exp (-π*u*t)) < 0 := by
  let f (t : ℝ) := -(A t * Real.exp (-π*u*t))
  have h (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) : 0 < f t :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (A_neg ht) (Real.exp_pos _))
  have hi : Integrable f (volume.restrict (Set.Ioi 0)) := (kernel_integrable hu).neg
  have hp : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (h t ht).le
  have hl : 0 < ∫ t in Set.Ioi 0, f t := by
    rw [integral_pos_iff_support_of_nonneg_ae hp hi]
    apply lt_of_lt_of_le _ (measure_mono (show Set.Ioi (0:ℝ) ⊆ Function.support f from
      fun t ht => (h t ht).ne'))
    rw [Measure.restrict_apply_self]
    exact isOpen_Ioi.measure_pos _ Set.nonempty_Ioi
  simpa only [f,integral_neg,neg_pos] using hl

theorem eight_zero (x : Space 8) (hx : √2 ≤ ‖x‖) (hz : g x = 0) :
    ∃ n : ℕ, ‖x‖^2 = 2*n := by
  have h2 : 2 ≤ ‖x‖^2 := by
    nlinarith [Real.sqrt_nonneg (2:ℝ),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rcases h2.eq_or_lt with h|h
  · exact ⟨1,by simp [h]⟩
  rw [g_apply_eq_gRadial_norm_sq,gRadial_eq_integral_A h] at hz
  have hz' : (∫ t in Set.Ioi (0:ℝ), (A t:ℂ) * Real.exp (-π*‖x‖^2*t)) ≠ 0 := by
    have hi := (kernel_neg h).ne
    rw [← show (fun t : ℝ => ((A t * Real.exp (-π*‖x‖^2*t):ℝ):ℂ)) =
            (fun t : ℝ => (A t:ℂ) * Real.exp (-π*‖x‖^2*t)) by funext t; exact Complex.ofReal_mul _ _]
    erw [integral_ofReal (𝕜 := ℂ) (f := fun t => A t * Real.exp (-π*‖x‖^2*t))]
    exact Complex.ofReal_ne_zero.mpr hi
  have hs : Real.sin (π * ‖x‖^2 / 2) = 0 := by
    by_contra hne
    have hp : (π / 2160 : ℂ) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
    exact (mul_ne_zero (mul_ne_zero hp (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hne))) hz') hz
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hs
  have he : ‖x‖^2 = 2 * (m:ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have hn : 0 ≤ m := by exact_mod_cast (by linarith : (0:ℝ) ≤ m)
  exact ⟨m.toNat,by rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg hn]; exact he⟩


#print axioms kernel_integrable
#print axioms kernel_neg
#print axioms eight_zero
end Sharpness.Packing.Strict
