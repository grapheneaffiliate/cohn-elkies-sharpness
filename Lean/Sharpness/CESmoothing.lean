import Sharpness.CESpectralTail

/-! A positive radial smoothing kernel, independent of the LP competitor. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Function MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ}

private theorem re_integral {f : Space d → ℂ} (hf : Integrable f) :
    (∫ x, (f x).re) = (∫ x, f x).re := integral_re hf

private theorem real_radial_convolution (u v : 𝓢(Space d, ℂ))
    (hu : IsRadial (u : Space d → ℂ)) (hv : IsRadial (v : Space d → ℂ))
    (hui : ∀ x, (u x).im = 0) (hvi : ∀ x, (v x).im = 0) :
    ∃ w : 𝓢(Space d, ℂ), IsRadial (w : Space d → ℂ) ∧ (∀ x, (w x).im = 0) ∧
      (∀ x, (w x).re = ∫ y, (u y).re * (v (x-y)).re) ∧
      ∀ x, 𝓕 w x = 𝓕 u x * 𝓕 v x := by
  let w := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) u v
  have hw (x : Space d) : w x = ∫ y, u y * v (x-y) := by
    simp only [w,SchwartzMap.convolution_apply,convolution_def,ContinuousLinearMap.mul_apply']
  have hW (x : Space d) : 𝓕 w x = 𝓕 u x * 𝓕 v x := by
    simp only [w,SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply']
  have hwr : IsRadial (𝓕 (w : Space d → ℂ)) := by
    intro x y hxy
    change 𝓕 w x = 𝓕 w y
    rw [hW,hW]
    exact congrArg₂ (· * ·) (radial_fourier hu hxy) (radial_fourier hv hxy)
  refine ⟨w,?_,?_,?_,hW⟩
  · intro x y hxy
    have heq := w.continuous.fourierInv_fourier_eq w.integrable ((𝓕 w).integrable (μ := volume))
    rw [← heq,Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg]
    apply radial_fourier hwr
    change ‖-x‖ = ‖-y‖
    rw [norm_neg,norm_neg]
    exact hxy
  · intro x
    rw [hw,← Complex.conj_eq_iff_im,← integral_conj]
    congr 1
    funext y
    rw [map_mul,Complex.conj_eq_iff_im.mpr (hui y),Complex.conj_eq_iff_im.mpr (hvi (x-y))]
  intro x
  have hi : Integrable (fun y => u y * v (x-y)) := by
    refine (u.integrable.norm.mul_const ((SchwartzMap.seminorm ℝ 0 0) v)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (v.norm_le_seminorm ℝ _) (norm_nonneg _)
  rw [hw,← re_integral hi]
  simp only [Complex.mul_re,hui,zero_mul,sub_zero]

/-- The normalizer has both nonnegative physical and nonnegative spectral values. -/
theorem smoothing_kernel {t : ℝ} (ht : 0 < t) :
    ∃ h : 𝓢(Space d, ℂ), Feasible h t ∧ (𝓕 h 0).re = 1 ∧
      (∀ x, 0 ≤ (h x).re) ∧ ∀ x, ‖𝓕 h x‖ ≤ 1 := by
  obtain ⟨u,hu,hui,hup,hu0,huz⟩ := bump_exists (Space d) (half_pos ht)
  obtain ⟨w,hwr,hwi,hw,hW⟩ := real_radial_convolution u u hu hu hui hui
  have hui' (x : Space d) : (𝓕 u x).im = 0 := transform_real hu hui x
  have hup' : 0 < (𝓕 u 0).re := by
    have hi := u.integrable (μ := (volume : Measure (Space d)))
    have hpos : 0 < ∫ x, (u x).re := integral_pos_of_integrable_nonneg_ne_zero
      (x := 0) (Complex.continuous_re.comp u.continuous) hi.re hup (by simp [hu0])
    rwa [re_integral hi,integral_at_zero] at hpos
  have hwp (x : Space d) : 0 ≤ (w x).re := by
    rw [hw]
    exact integral_nonneg (fun y => mul_nonneg (hup y) (hup _))
  have hwf : Feasible w t := by
    refine ⟨hwr,hwi,transform_real hwr hwi,?_,?_,?_⟩
    · rw [hW,Complex.mul_re,hui',zero_mul,sub_zero]
      exact mul_pos hup' hup'
    · intro x
      rw [hW,Complex.mul_re,hui',zero_mul,sub_zero]
      exact mul_self_nonneg _
    intro x hx
    have heq (y : Space d) : (u y).re * (u (x-y)).re = 0 := by
      rcases le_or_gt (t/2) ‖y‖ with hy | hy
      · rw [huz y hy,Complex.zero_re,zero_mul]
      have hxy : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
      rw [huz (x-y) (by linarith),Complex.zero_re,mul_zero]
    simp [hw,heq]
  obtain ⟨h,hh,hh0,hhw⟩ := normalize_test hwf
  have hp (x : Space d) : 0 ≤ (h x).re := by
    rw [hhw]
    exact mul_nonneg (inv_pos.mpr hwf.pos).le (hwp x)
  refine ⟨h,hh,hh0,hp,?_⟩
  have hn (x : Space d) : ‖h x‖ = (h x).re := by
    have he : ((h x).re : ℂ) = h x := by simpa [hh.real] using Complex.re_add_im (h x)
    conv_lhs => rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp x)]
  intro x
  refine (Real.norm_fourier_le_integral_norm (h : Space d → ℂ) x).trans_eq ?_
  simp only [hn]
  rw [re_integral h.integrable,integral_at_zero,hh0]

/-- Smoothing increases the allowed separation by at most the kernel radius
and multiplies the Fourier transform by the same function for every input. -/
theorem smoothing_convolution {t r : ℝ} {h f : 𝓢(Space d, ℂ)}
    (hh : Feasible h t) (hp : ∀ x, 0 ≤ (h x).re) (hf : Feasible f r) :
    ∃ g : 𝓢(Space d, ℂ), Feasible g (r+t) ∧ ∀ x, 𝓕 g x = 𝓕 h x * 𝓕 f x := by
  obtain ⟨g,hgr,hgi,hg,hG⟩ :=
    real_radial_convolution h f hh.radial hf.radial hh.real hf.real
  refine ⟨g,⟨hgr,hgi,transform_real hgr hgi,?_,?_,?_⟩,hG⟩
  · rw [hG,Complex.mul_re,hh.realHat,zero_mul,sub_zero]
    exact mul_pos hh.pos hf.pos
  · intro x
    rw [hG,Complex.mul_re,hh.realHat,zero_mul,sub_zero]
    exact mul_nonneg (hh.nonneg x) (hf.nonneg x)
  intro x hx
  rw [hg]
  apply integral_nonpos_of_ae
  refine .of_forall fun y => ?_
  change (h y).re * (f (x-y)).re ≤ 0
  rcases le_or_gt t ‖y‖ with hy | hy
  · rw [le_antisymm (hh.tail _ hy) (hp y),zero_mul]
  have hxy : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
  exact mul_nonpos_of_nonneg_of_nonpos (hp y) (hf.tail _ (by linarith))

theorem smoothing {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ {r : ℝ} {f : 𝓢(Space d, ℂ)}, Feasible f r →
      ∃ g : 𝓢(Space d, ℂ), Feasible g (r+t) ∧ (𝓕 g 0).re = (𝓕 f 0).re ∧
        (∀ x, ‖𝓕 g x‖ ≤ ‖𝓕 f x‖) ∧ ∀ x, B < ‖x‖ → 2 * ‖𝓕 g x‖ ≤ ‖𝓕 f x‖ := by
  obtain ⟨h,hh,hh0,hp,hn⟩ := smoothing_kernel (d := d) ht
  obtain ⟨C,hC,hdec⟩ := (𝓕 h).decay 1 0
  simp only [pow_one,norm_iteratedFDeriv_zero] at hdec
  refine ⟨2*C,by positivity,?_⟩
  intro r f hf
  obtain ⟨g,hg,hG⟩ := smoothing_convolution hh hp hf
  refine ⟨g,hg,?_,?_,?_⟩
  · rw [hG,Complex.mul_re,hh0,hh.realHat,one_mul,zero_mul,sub_zero]
  · intro x
    rw [hG,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hn x)
  intro x hx
  have hle : 2 * ‖𝓕 h x‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < ‖x‖ by linarith)
    linarith only [hdec x,hx]
  rw [hG,norm_mul,← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) hle

#print axioms smoothing_kernel
#print axioms smoothing_convolution
#print axioms smoothing
end Sharpness.Packing
