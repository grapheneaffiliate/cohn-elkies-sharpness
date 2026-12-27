import WinSquare

/-! Integrability of a translated product and its polynomial weights. -/
set_option autoImplicit false
set_option maxHeartbeats 190000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


abbrev pairVol (d : ℕ) := (volume : Measure (Space d)).prod (volume : Measure (Space d))

variable {F G : Space d → ℝ}

theorem shifted (hc : Continuous F) (hd : Continuous G) (hf : Integrable F) (hg : Integrable G) :
    Integrable (fun z : Space d × Space d => F z.1 * G (z.1-z.2)) (pairVol d) := by
  have hc' : Continuous (fun z : Space d × Space d => F z.1 * G (z.1-z.2)) :=
    (hc.comp continuous_fst).mul (hd.comp (continuous_fst.sub continuous_snd))
  have hs (x : Space d) : Integrable (fun y => F x * G (x-y)) :=
    (hg.comp_sub_left x).const_mul (F x)
  have he (x : Space d) :
      (∫ y : Space d, ‖F x * G (x-y)‖) = ‖F x‖ * (∫ y, ‖G y‖) := by
    simp only [norm_mul,integral_const_mul,integral_sub_left_eq_self (fun y => ‖G y‖)]
  have hi : Integrable (fun x => ∫ y : Space d, ‖F x * G (x-y)‖) := by
    simp only [he]
    exact hf.norm.mul_const _
  exact (integrable_prod_iff (μ:=volume) (ν:=volume) hc'.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall hs,hi⟩

theorem triangle_power (x y : Space d) (n : ℕ) :
    ‖y‖^n ≤ 2^n * (‖x‖^n + ‖x-y‖^n) := by
  have ht : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by simpa using norm_sub_le x (x-y)
  rcases le_total ‖x‖ ‖x-y‖ with h|h
  · refine (pow_le_pow_left₀ (norm_nonneg _) (show ‖y‖ ≤ 2*‖x-y‖ by linarith) n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (show ‖y‖ ≤ 2*‖x‖ by linarith) n).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem shifted_moment (hc : Continuous F) (hd : Continuous G)
    (hf : Integrable F) (hg : Integrable G) (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (hi : Integrable (fun x => ‖x‖^n * F x)) (hj : Integrable (fun x => ‖x‖^n * G x)) :
    Integrable (fun z : Space d × Space d => ‖z.2‖^n * (F z.1 * G (z.1-z.2))) (pairVol d) := by
  have hu := shifted ((continuous_norm.pow n).mul hc) hd hi hg
  have hv := shifted hc ((continuous_norm.pow n).mul hd) hf hj
  have hs : Continuous (fun z : Space d × Space d => ‖z.2‖^n * (F z.1 * G (z.1-z.2))) :=
    (continuous_snd.norm.pow n).mul
      ((hc.comp continuous_fst).mul (hd.comp (continuous_fst.sub continuous_snd)))
  refine ((hu.add hv).const_mul ((2:ℝ)^n)).mono' hs.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hp := mul_nonneg (hF z.1) (hG (z.1-z.2))
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hp)]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  refine (mul_le_mul_of_nonneg_right (triangle_power z.1 z.2 n) hp).trans ?_
  exact le_of_eq (by ring)


#print axioms shifted
#print axioms triangle_power
#print axioms shifted_moment
end Sharpness.Packing.Window
