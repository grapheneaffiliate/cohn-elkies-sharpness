import Sharpness.CESpectralTail

/-! Uniform control of physical tails near equality by positive definite cutoffs. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Metric Filter MeasureTheory Function
open scoped Topology FourierTransform SchwartzMap ComplexConjugate
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r t : ℝ} {f g : 𝓢(Space d, ℂ)}

private theorem conv_nonneg (hf : ∀ x, (f x).im = 0) (hg : ∀ x, (g x).im = 0)
    (hfp : ∀ x, 0 ≤ (f x).re) (hgp : ∀ x, 0 ≤ (g x).re) (x : Space d) :
    0 ≤ (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g x).re := by
  simp only [SchwartzMap.convolution_apply,convolution_def,ContinuousLinearMap.mul_apply']
  by_cases h : Integrable (fun y => f y * g (x-y)) volume
  · have he : (∫ y, (f y * g (x-y)).re) = (∫ y, f y * g (x-y)).re := integral_re h
    rw [← he]
    apply integral_nonneg
    intro y
    change 0 ≤ (f y * g (x-y)).re
    rw [Complex.mul_re,hf,hg,zero_mul,sub_zero]
    exact mul_nonneg (hfp _) (hgp _)
  · rw [integral_undef h]
    exact le_rfl

/-- A radial nonnegative compactly supported multiplier with nonnegative
Fourier transform and value one at zero. -/
theorem unit_cutoff (d : ℕ) :
    ∃ g : 𝓢(Space d, ℂ), Feasible g 1 ∧ (g 0).re = 1 ∧ ∀ x, 0 ≤ (g x).re := by
  obtain ⟨u,hu,hui,hup,hu0,huz⟩ := bump_exists (Space d) (by norm_num : 0 < (1:ℝ)/2)
  let v := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) u u
  have hv (x : Space d) : v x = ∫ y, u y * u (x-y) := by
    simp only [v,SchwartzMap.convolution_apply,convolution_def,ContinuousLinearMap.mul_apply']
  have hV (x : Space d) : 𝓕 v x = 𝓕 u x * 𝓕 u x := by
    simp only [v,SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply']
  have hvi (x : Space d) : (𝓕 u x).im = 0 := transform_real hu hui x
  have hu' : 0 < (𝓕 u 0).re := by
    rw [← integral_re_zero]
    exact integral_pos_of_integrable_nonneg_ne_zero (x:=0)
      (Complex.continuous_re.comp u.continuous) (u.integrable (μ:=volume)).re hup
      (by simp [hu0])
  have hvr : IsRadial (𝓕 (v : Space d → ℂ)) := by
    intro x y hxy
    change 𝓕 v x = 𝓕 v y
    have heq : 𝓕 u x = 𝓕 u y := radial_fourier hu hxy
    rw [hV,hV,heq]
  have hfeas : Feasible v 1 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x y hxy
      have heq := v.continuous.fourierInv_fourier_eq v.integrable ((𝓕 v).integrable (μ:=volume))
      rw [← heq,Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg]
      apply radial_fourier hvr
      change ‖-x‖ = ‖-y‖
      rw [norm_neg,norm_neg]
      exact hxy
    · intro x
      rw [hv,← Complex.conj_eq_iff_im,← integral_conj]
      congr 1
      funext y
      rw [map_mul,Complex.conj_eq_iff_im.mpr (hui y),Complex.conj_eq_iff_im.mpr (hui (x-y))]
    · intro x
      rw [hV,Complex.mul_im,hvi]
      ring
    · rw [hV,Complex.mul_re,hvi,zero_mul,sub_zero]
      exact mul_pos hu' hu'
    · intro x
      rw [hV,Complex.mul_re,hvi,zero_mul,sub_zero]
      exact mul_self_nonneg _
    · intro x hx
      have heq (y : Space d) : u y * u (x-y) = 0 := by
        rcases le_or_gt (1/2) ‖y‖ with hy | hy
        · rw [huz y hy,zero_mul]
        have hxy : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
        rw [huz (x-y) (by linarith),mul_zero]
      simp [hv,heq]
  have hi := inv_pos.mpr hfeas.first_pos
  refine ⟨_,feasible_scale hi hfeas,?_,?_⟩
  · simpa using inv_mul_cancel₀ hfeas.first_pos.ne'
  · intro x
    have hn : 0 ≤ (v x).re := conv_nonneg hui hui hup hup x
    simpa using mul_nonneg hi.le hn

theorem broad_cutoff (d : ℕ) (hr : 0 < r) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, r ≤ B ∧ ∃ g : 𝓢(Space d, ℂ), Feasible g B ∧ (g 0).re = 1 ∧
      (∀ x, 0 ≤ (g x).re) ∧ ∀ x, ‖x‖ < r → 1-η ≤ (g x).re := by
  obtain ⟨u,hu,hu0,hup⟩ := unit_cutoff d
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp
    ((Complex.continuous_re.comp u.continuous).continuousAt (x:=0)) η hη
  let a := δ/r
  have ha := div_pos hδ hr
  let g : 𝓢(Space d,ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scale ha) u
  have hg (x : Space d) : g x = u (a • x) := rfl
  have hG (x : Space d) :
      𝓕 g x = (a^Module.finrank ℝ (Space d))⁻¹ • 𝓕 u (a⁻¹ • x) := rescale u ha x
  refine ⟨max r (1/a),le_max_left _ _,g,⟨?_,fun _ => hu.real _,?_,?_,?_,?_⟩,
    by rw [hg,smul_zero,hu0],fun _ => hup _,?_⟩
  · intro x y hxy
    rw [hg,hg]
    apply hu.radial
    change ‖x‖ = ‖y‖ at hxy
    change ‖a • x‖ = ‖a • y‖
    rw [norm_smul,norm_smul,hxy]
  · intro x
    rw [hG,Complex.smul_im,hu.realHat,smul_zero]
  · rw [hG,smul_zero,Complex.smul_re,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (pow_pos ha _)) hu.pos
  · intro x
    rw [hG,Complex.smul_re,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _)) (hu.nonneg _)
  · intro x hx
    rw [hg]
    apply hu.tail
    rw [norm_smul,Real.norm_of_nonneg ha.le,mul_comm,← div_le_iff₀ ha]
    exact (le_max_right _ _).trans hx
  · intro x hx
    have hax : dist (a • x) 0 < δ := by
      rw [dist_zero_right,norm_smul,Real.norm_of_nonneg ha.le]
      exact (mul_lt_mul_of_pos_left hx ha).trans_eq (div_mul_cancel₀ δ hr.ne')
    have h := hcont hax
    change dist (u (a • x)).re (u 0).re < η at h
    rw [hu0,Real.dist_eq] at h
    rw [hg]
    linarith only [(abs_lt.mp h).1]

/-- Multiplying a feasible test by a nonnegative Fourier-positive
multiplier cannot make its integral exceed the original value at zero. -/
theorem cutoff_product (hl : LP d r = 1) (hf : Feasible f r) (hg : Feasible g t)
    (hg0 : (g 0).re = 1) (hgp : ∀ x, 0 ≤ (g x).re) :
    ∃ h : 𝓢(Space d, ℂ), (∀ x, (h x).re = (f x).re * (g x).re) ∧
      (𝓕 h 0).re ≤ (f 0).re := by
  let H := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g)
  let h : 𝓢(Space d, ℂ) := 𝓕 H
  have hh (x : Space d) : h x = f x * g x := by
    simp only [h,H,SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply',fourier_square hf.radial,fourier_square hg.radial]
  have hre (x : Space d) : (h x).re = (f x).re * (g x).re := by
    rw [hh,Complex.mul_re,hf.real,zero_mul,sub_zero]
  refine ⟨h,hre,?_⟩
  by_cases hp : 0 < (𝓕 h 0).re
  · have hrad : IsRadial (h : Space d → ℂ) := by
      intro x y hxy
      rw [hh,hh,hf.radial hxy,hg.radial hxy]
    have hreal (x : Space d) : (h x).im = 0 := by
      rw [hh,Complex.mul_im,hf.real,hg.real,mul_zero,zero_mul,zero_add]
    have hH : 𝓕 h = H := by
      rw [← FourierPair.fourierInv_fourier_eq (F:=𝓢(Space d,ℂ)) (𝓕 h),fourier_square hrad]
      exact FourierPair.fourierInv_fourier_eq (F:=𝓢(Space d,ℂ)) H
    have hfeas : Feasible h r := by
      refine ⟨hrad,hreal,transform_real hrad hreal,hp,?_,?_⟩
      · intro x
        rw [hH]
        exact conv_nonneg hf.realHat hg.realHat hf.nonneg hg.nonneg x
      · intro x hx
        rw [hre]
        exact mul_nonpos_of_nonpos_of_nonneg (hf.tail x hx) (hgp x)
    have hle : LP d r ≤ cost h := csInf_le (ratios_bdd _ _) ⟨h,hfeas,rfl⟩
    rw [hl,cost,hre,hg0,mul_one,le_div_iff₀ hp,one_mul] at hle
    exact hle
  · exact (le_of_not_gt hp).trans hf.first_pos.le

private theorem physical_estimate (hl : LP d r = 1) (hf : Feasible f r)
    (hn : (𝓕 f 0).re = 1) (hc : (f 0).re ≤ 2) (ht : r ≤ t) (hg : Feasible g t)
    (hg0 : (g 0).re = 1) (hgp : ∀ x, 0 ≤ (g x).re)
    {η : ℝ} (hga : ∀ x, ‖x‖ < r → 1-η ≤ (g x).re) :
    (∫ x in (closedBall (0:Space d) t)ᶜ, ‖f x‖) ≤
      (f 0).re - 1 + vol d r * (2*η) := by
  obtain ⟨h,hh,hH⟩ := cutoff_product hl hf hg hg0 hgp
  let A := (closedBall (0:Space d) t)ᶜ
  let B := ball (0:Space d) r
  have hm : MeasurableSet A := measurableSet_closedBall.compl
  have hB : MeasurableSet B := measurableSet_ball
  have hi : Integrable (A.indicator (fun x => ‖f x‖)) volume :=
    ((f.integrable (μ:=volume)).norm).indicator hm
  have hj : Integrable (B.indicator (fun _ => 2*η)) volume :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator hB
  have hu (x : Space d) : (g x).re ≤ 1 :=
    (Complex.re_le_norm _).trans ((majorant hg x).trans_eq hg0)
  have hpt (x : Space d) :
      A.indicator (fun y => ‖f y‖) x ≤ (h x).re - (f x).re + B.indicator (fun _ => 2*η) x := by
    rw [hh]
    by_cases hxr : ‖x‖ < r
    · have hx : x ∉ A := by
        simp only [A,Set.mem_compl_iff,not_not,mem_closedBall,dist_zero_right]
        exact hxr.le.trans ht
      have hx' : x ∈ B := by simpa only [B,mem_ball,dist_zero_right] using hxr
      rw [Set.indicator_of_notMem hx,Set.indicator_of_mem hx']
      have hfx := (Complex.re_le_norm _).trans ((majorant hf x).trans hc)
      have hmul := mul_le_mul_of_nonneg_right hfx (sub_nonneg.mpr (hu x))
      linarith only [hmul,hga x hxr]
    have hfx := hf.tail x (le_of_not_gt hxr)
    have hx' : x ∉ B := by simpa only [B,mem_ball,dist_zero_right] using hxr
    rw [Set.indicator_of_notMem hx',add_zero]
    by_cases hx : x ∈ A
    · have ht' : t ≤ ‖x‖ := by
        change x ∉ closedBall (0:Space d) t at hx
        simp only [mem_closedBall,dist_zero_right,not_le] at hx
        exact hx.le
      have hz := le_antisymm (hg.tail x ht') (hgp x)
      have hreal : ((f x).re:ℂ) = f x := Complex.ext rfl (hf.real x).symm
      rw [Set.indicator_of_mem hx,hz,mul_zero,zero_sub]
      exact le_of_eq ((congrArg norm hreal.symm).trans (by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hfx]))
    rw [Set.indicator_of_notMem hx,sub_nonneg]
    exact le_mul_of_le_one_right hfx (hu x)
  have hfI : Integrable (fun x => (f x).re) volume := (f.integrable (μ:=volume)).re
  have hhI : Integrable (fun x => (h x).re) volume := (h.integrable (μ:=volume)).re
  have hle := integral_mono hi ((hhI.sub hfI).add hj) hpt
  rw [integral_indicator hm,integral_add' (hhI.sub hfI) hj,integral_sub' hhI hfI,
    integral_re_zero,integral_re_zero,hn,integral_indicator hB,setIntegral_const,smul_eq_mul] at hle
  apply hle.trans
  exact add_le_add (sub_le_sub hH le_rfl) le_rfl

theorem physical_tail (hr : 0 < r) (hl : LP d r = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ f : 𝓢(Space d, ℂ), Feasible f r →
      (𝓕 f 0).re = 1 → (f 0).re < 1+δ →
        (∫ x in (closedBall (0:Space d) B)ᶜ, ‖f x‖) ≤ ε := by
  let η := ε / (4*(vol d r + 1))
  have hv : 0 ≤ vol d r := ENNReal.toReal_nonneg
  have hη : 0 < η := by unfold η; positivity
  have he : η * (4*(vol d r + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨B,hB,g,hg,hg0,hgp,hga⟩ := broad_cutoff d hr hη
  refine ⟨B,hr.trans_le hB,min 1 (ε/2),by positivity,?_⟩
  intro f hf hn hc
  have hle : (f 0).re ≤ 2 := by linarith only [hc,min_le_left (1:ℝ) (ε/2)]
  apply (physical_estimate hl hf hn hle hB hg hg0 hgp hga).trans
  linarith only [hc,min_le_right (1:ℝ) (ε/2),he,hη]

#print axioms unit_cutoff
#print axioms broad_cutoff
#print axioms cutoff_product
#print axioms physical_tail
end Sharpness.Packing
