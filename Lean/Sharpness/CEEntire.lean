import Sharpness.CESaturated
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Exponential type of a Fourier transform on each complexified real line. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Metric Filter
open scoped Topology FourierTransform Real RealInnerProductSpace SchwartzMap
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ}

private def linePhase (e x : Space d) : ℂ :=
  ((-2*π*⟪e,x⟫ : ℝ) : ℂ) * Complex.I

private theorem linePhase_le {e x : Space d} (he : ‖e‖ = 1) {B : ℝ} (hx : ‖x‖ ≤ B) :
    ‖linePhase e x‖ ≤ 2*π*B := by
  have hi := abs_real_inner_le_norm e x
  rw [he,one_mul] at hi
  rw [linePhase,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (hi.trans hx) (by positivity)

/-- The growth exponent is bounded by the support radius times the Fourier
normalization factor, with prefactor given by the integral of the norm. -/
theorem entire_line_bound (f : Space d → ℂ) (hf : Integrable f) (e : Space d) (he : ‖e‖ = 1)
    {B : ℝ} (hB : 0 < B) (hb : ∀ x : Space d, B < ‖x‖ → f x = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ t : ℝ, F t = 𝓕 f (t • e)) ∧
      ∀ z, ‖F z‖ ≤ (∫ x, ‖f x‖) * Real.exp (2*π*B * ‖z‖) := by
  let D := 2*π*B
  have hD : 0 < D := by unfold D; positivity
  let g (z : ℂ) (x : Space d) := Complex.exp (z * linePhase e x) * f x
  let g' (z : ℂ) (x : Space d) := g z x * linePhase e x
  have hm (z : ℂ) : AEStronglyMeasurable (g z) volume := by
    have h : Continuous (fun x => Complex.exp (z * linePhase e x)) := by
      unfold linePhase
      fun_prop
    exact h.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hg (z : ℂ) (x : Space d) : ‖g z x‖ ≤ ‖f x‖ * Real.exp (D * ‖z‖) := by
    by_cases hx : B < ‖x‖
    · simp [g,hb x hx]
    unfold g
    rw [norm_mul,mul_comm,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (linePhase_le he (le_of_not_gt hx)) (norm_nonneg _)
  refine ⟨fun z => ∫ x, g z x,?_,?_,?_⟩
  · intro z
    let b (x : Space d) := ‖f x‖ * Real.exp (D * (‖z‖+1)) * D
    have hbi : Integrable b volume := (hf.norm.mul_const _).mul_const _
    have hi : Integrable (g z) volume :=
      (hf.norm.mul_const _).mono' (hm z) (.of_forall (hg z))
    have hm' : AEStronglyMeasurable (g' z) volume := by
      have h : Continuous (linePhase e) := by unfold linePhase; fun_prop
      exact (hm z).mul h.aestronglyMeasurable
    have hs : ball (0 : ℂ) (‖z‖+1) ∈ 𝓝 z := isOpen_ball.mem_nhds (by simp [mem_ball])
    have hbound (x : Space d) (w : ℂ) (hw : w ∈ ball (0 : ℂ) (‖z‖+1)) :
        ‖g' w x‖ ≤ b x := by
      by_cases hx : B < ‖x‖
      · simp [g',g,b,hb x hx]
      have hw' : ‖w‖ ≤ ‖z‖+1 := by simpa only [dist_zero_right] using (mem_ball.mp hw).le
      unfold g' b
      rw [norm_mul]
      refine mul_le_mul ((hg w x).trans ?_) (linePhase_le he (le_of_not_gt hx))
        (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hw' hD.le)) (norm_nonneg _)
    have hdiff (x : Space d) (w : ℂ) : HasDerivAt (g · x) (g' w x) w := by
      simpa only [g',g,one_mul,mul_assoc,mul_comm,mul_left_comm] using
        (((hasDerivAt_id' w).mul_const (linePhase e x)).cexp.mul_const (f x))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g) (F' := g') hs
      (.of_forall hm) hi hm' (.of_forall hbound) hbi
      (.of_forall fun x w _ => hdiff x w)).2.differentiableAt
  · intro t
    rw [Real.fourier_eq']
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [g,linePhase,smul_eq_mul,real_inner_smul_right,real_inner_comm x e,Complex.ofReal_mul]
    congr 2
    ring
  intro z
  have h := norm_integral_le_of_norm_le (f := g z)
    (hf.norm.mul_const (Real.exp (D * ‖z‖))) (.of_forall (hg z))
  rw [integral_mul_const] at h
  exact h

theorem entire_line (f : 𝓢(Space d, ℂ)) (e : Space d) (he : ‖e‖ = 1)
    {B : ℝ} (hB : 0 < B) (hb : ∀ x : Space d, B < ‖x‖ → f x = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ t : ℝ, F t = 𝓕 f (t • e)) ∧
      ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ z, ‖F z‖ ≤ C * Real.exp (D * ‖z‖) := by
  obtain ⟨F,hF,ht,hg⟩ := entire_line_bound f f.integrable e he hB hb
  have hp : 0 ≤ ∫ x, ‖f x‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨F,hF,?_,(∫ x, ‖f x‖)+1,2*π*B,by positivity,by positivity,fun z => ?_⟩
  · simpa only [SchwartzMap.fourier_coe] using ht
  exact (hg z).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- Truncating an integrable function on a measurable set costs at most its
discarded norm integral, uniformly over all real frequencies. -/
theorem fourier_cut_bound (f : Space d → ℂ) (hf : Integrable f) {S : Set (Space d)}
    (hS : MeasurableSet S) (w : Space d) :
    ‖𝓕 (S.indicator f) w - 𝓕 f w‖ ≤ ∫ x in Sᶜ, ‖f x‖ := by
  let g (x : Space d) := Complex.exp (linePhase w x) * f x
  have hn (x : Space d) : ‖g x‖ = ‖f x‖ := by simp [g,linePhase,Complex.norm_exp]
  have hi : Integrable g := by
    refine hf.norm.mono' ?_ (.of_forall fun x => (hn x).le)
    have hc : Continuous (fun x => Complex.exp (linePhase w x)) := by
      unfold linePhase
      fun_prop
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have h : 𝓕 (S.indicator f) w = ∫ x in S, g x := by
    rw [Real.fourier_eq',← integral_indicator hS]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ S <;> simp [g,linePhase,smul_eq_mul,real_inner_comm w x,hx]
  have h' : 𝓕 f w = ∫ x, g x := by
    rw [Real.fourier_eq']
    simp only [g,linePhase,smul_eq_mul,real_inner_comm w]
  rw [h,h',← integral_add_compl hS hi,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg]
  simpa only [hn] using (norm_integral_le_integral_norm (μ := volume.restrict Sᶜ) g)

/-- The extension of the ball truncation approximates all real frequencies
on the line, with error controlled by the tail of the original function. -/
theorem entire_line_tail (f : 𝓢(Space d, ℂ)) (e : Space d) (he : ‖e‖ = 1)
    {B : ℝ} (hB : 0 < B) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ t : ℝ, ‖F t - 𝓕 f (t • e)‖ ≤ ∫ x in (closedBall (0 : Space d) B)ᶜ, ‖f x‖) ∧
      ∀ z, ‖F z‖ ≤ (∫ x, ‖f x‖) * Real.exp (2*π*B * ‖z‖) := by
  let S := closedBall (0 : Space d) B
  have hS : MeasurableSet S := measurableSet_closedBall
  let g := S.indicator (fun x => f x)
  have hi : Integrable g := f.integrable.indicator hS
  have hb (x : Space d) (hx : B < ‖x‖) : g x = 0 := by
    exact Set.indicator_of_notMem (by simp [S,mem_closedBall,hx.not_ge]) _
  obtain ⟨F,hF,ht,hg⟩ := entire_line_bound g hi e he hB hb
  refine ⟨F,hF,?_,?_⟩
  · intro t
    rw [ht,SchwartzMap.fourier_coe]
    exact fourier_cut_bound f f.integrable hS (t • e)
  intro z
  refine (hg z).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  refine integral_mono hi.norm f.integrable.norm ?_
  intro x
  by_cases hx : x ∈ S <;> simp [g,hx]

#print axioms fourier_cut_bound
#print axioms entire_line_tail
#print axioms entire_line_bound
#print axioms entire_line
end Sharpness.Packing
