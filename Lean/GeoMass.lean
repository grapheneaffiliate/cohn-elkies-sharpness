import GeoWeight

/-! The potential inequality forces full lower density throughout the interior. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Strain
variable {L T δ : ℝ} {c y z : Space d}

def contribution (L T : ℝ) (c : Space d) (f : Space d → ℂ) (x z : Space d) :=
  weight L T c x * (f (z-x)).re + modErr L f (z-x)

theorem total (hf : IntegrableOptimizer r f) : ∫ z, (f z).re = 1 := by
  have h : (∫ z, f z) = 𝓕 f 0 := by
    rw [Real.fourier_eq']
    simp
  have h₁ : (∫ z, (f z).re) = (∫ z, f z).re := integral_re hf.int
  rw [h₁,h,hf.originHat,Complex.one_re]

theorem piece_int (hf : IntegrableOptimizer r f) (hL : 0 < L) (T : ℝ) (c x : Space d) :
    Integrable (contribution L T c f x) ∧
    (∫ z, contribution L T c f x z) ≤ 1 + ∫ z, modErr L f z := by
  have h1 : Integrable (fun z => weight L T c x * (f (z-x)).re) :=
    (hf.int.re.comp_sub_right x).const_mul (weight L T c x)
  have h2 := (mod_int hL hf).comp_sub_right x
  refine ⟨h1.add h2,?_⟩
  unfold contribution
  rw [integral_add h1 h2,integral_const_mul,
    integral_sub_right_eq_self (fun z => (f z).re) x,integral_sub_right_eq_self (modErr L f) x,
    total hf,mul_one]
  exact add_le_add (clamp_le _) le_rfl

theorem lower_piece (hL : 0 < L) (T : ℝ) (c : Space d) (f : Space d → ℂ) (z x : Space d) :
    weight L T c z * (f (z-x)).re ≤ contribution L T c f x z := by
  unfold contribution modErr
  have hh := (le_abs_self ((weight L T c z - weight L T c x) * (f (z-x)).re))
  rw [abs_mul] at hh
  have hv := hh.trans (mul_le_mul (weight_le hL T z x c) (Complex.abs_re_le_norm _)
    (abs_nonneg _) ((abs_nonneg _).trans (weight_le hL T z x c)))
  linarith only [hv]

theorem indicator_le (hL : 0 < L)
    (hl : ∀ z ∈ ball c T, 1 ≤ ∑ x ∈ s, (f (z-x)).re) (z : Space d) :
    ((ball c (T-L)).indicator (fun _ => (1:ℝ))) z ≤
       ∑ x ∈ s, contribution L T c f x z := by
  have h := sum_le_sum (s:=s) (fun x _ => lower_piece hL T c f z x)
  rw [← mul_sum] at h
  refine le_trans ?_ h
  by_cases hz : z ∈ ball c (T-L)
  · rw [Set.indicator_of_mem hz,weight_inner hL hz,one_mul]
    exact hl z (ball_subset_ball (sub_le_self _ hL.le) hz)
  rw [Set.indicator_of_notMem hz]
  by_cases ha : z ∈ ball c T
  · exact mul_nonneg (clamp_nn _) (zero_le_one.trans (hl z ha))
  rw [weight_outer hL ha,zero_mul]

theorem mass (hf : IntegrableOptimizer r f) (hL : 0 < L)
    (hl : ∀ z ∈ ball c T, 1 ≤ ∑ x ∈ s, (f (z-x)).re) :
    vol d (T-L) ≤ (s.card:ℝ) * (1 + ∫ z, modErr L f z) := by
  let U := ball c (T-L)
  have hi : Integrable (U.indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hi' (x : Space d) (_ : x ∈ s) := (piece_int hf hL T c x).1
  have h := integral_mono hi (integrable_finsetSum s hi') (indicator_le hL hl)
  have he : (∫ z, U.indicator (fun _ => (1:ℝ)) z) = vol d (T-L) := by
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one]
    exact congrArg ENNReal.toReal (Measure.addHaar_ball_center volume c _)
  rw [he,integral_finsetSum _ hi'] at h
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact h.trans (sum_le_sum (fun x _ => (piece_int hf hL T c x).2))

#print axioms total
#print axioms mass
end Strain
end Sharpness.Packing
