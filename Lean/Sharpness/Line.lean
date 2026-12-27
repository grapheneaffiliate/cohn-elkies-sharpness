import Sharpness.Gaussian

/-!
# The Fourier integral on a complex line

The derivative uses the same pointwise Gaussian assumption as the
function. Its majorant is uniform on the whole unit ball about the
point of differentiation.
-/

set_option autoImplicit false
open Filter Real MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform

namespace Sharpness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gaussian_integrable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {k : ℝ} (hk : 0 < k) : Integrable (fun v : V => Real.exp (-k * ‖v‖ ^ 2)) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (k : ℂ).re from hk) 0 (0 : V)
  simpa [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul] using hi.norm

theorem GaussianDecay.integrable {f : V → ℂ} {k : ℝ} (h : GaussianDecay f k)
    (hk : 0 < k) (hf : Continuous f) : Integrable f := by
  obtain ⟨D, _, hb⟩ := h
  exact ((gaussian_integrable V hk).const_mul D).mono'
    hf.aestronglyMeasurable (Eventually.of_forall hb)

noncomputable def fourierLine (f : V → ℂ) (e : V) (z : ℂ) :=
  ∫ v : V, integrand f e z v

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem integrand_diff (f : V → ℂ) (e v : V) (z : ℂ) :
    HasDerivAt (fun w => integrand f e w v) (integrand f e z v * phase e v) z := by
  have hp : HasDerivAt (fun w => phase e v * w) (phase e v) z := by
    simpa using (hasDerivAt_id' z).const_mul (phase e v)
  rw [integrand, mul_right_comm]
  exact hp.cexp.mul_const _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem integrand_cont {f : V → ℂ} (hf : Continuous f) (e : V) (z : ℂ) :
    Continuous (integrand f e z) := by
  unfold integrand phase
  fun_prop

theorem line_entire {f : V → ℂ} {e : V} {k : ℝ} (he : ‖e‖ = 1)
    (hf : Continuous f) (hk : 0 < k) (h : GaussianDecay f k) :
    Differentiable ℂ (fourierLine f e) := by
  intro w
  obtain ⟨D, hd, hb⟩ := h
  obtain ⟨l, hl, hlk⟩ := exists_between hk
  have hi := gaussian_integrable V (sub_pos.mpr hlk)
  have hi₀ : Integrable (integrand f e w) :=
    (hi.const_mul (D * Real.exp (π ^ 2 * w.im ^ 2 / l))).mono'
      (integrand_cont hf e w).aestronglyMeasurable
      (Eventually.of_forall (integrand_bound he hd hb hl w))
  let bound := fun v : V => (D * Real.exp (π ^ 2 * (‖w‖ + 2) ^ 2 / l)) *
    Real.exp (-(k-l) * ‖v‖ ^ 2)
  let derivand := fun (z : ℂ) (v : V) => integrand f e z v * phase e v
  have hc : Continuous (derivand w) := by
    have hphase : Continuous (phase e) := by unfold phase; fun_prop
    exact (integrand_cont hf _ _).mul hphase
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := bound) (F := integrand f e) (F' := derivand)
    (Metric.ball_mem_nhds w one_pos)
    (Eventually.of_forall fun z => (integrand_cont hf e z).aestronglyMeasurable)
    hi₀ hc.aestronglyMeasurable
    (Eventually.of_forall fun v z hz => derivative_bound he hd hb hl hz v)
    (hi.const_mul _) (Eventually.of_forall fun v z _ => integrand_diff f e v z)
  exact hdiff.2.differentiableAt

theorem line_real (f : V → ℂ) (e : V) (t : ℝ) :
    fourierLine f e t = 𝓕 f (t • e) := by
  rw [fourierLine, Real.fourier_eq']
  congr 1
  funext v
  rw [integrand, smul_eq_mul, real_inner_smul_right, phase]
  congr 2
  push_cast
  ring

theorem line_even {f : V → ℂ} (hf : ∀ v, f (-v) = f v) (e : V) (z : ℂ) :
    fourierLine f e (-z) = fourierLine f e z := by
  have hi : integrand f e (-z) = fun v => integrand f e z (-v) := by
    funext v
    simp only [integrand, phase, hf, inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul]
  unfold fourierLine
  rw [hi]
  exact integral_neg_eq_self (integrand f e z) volume

end Sharpness

#print axioms Sharpness.gaussian_integrable
#print axioms Sharpness.GaussianDecay.integrable
#print axioms Sharpness.line_entire
#print axioms Sharpness.line_real
#print axioms Sharpness.line_even
