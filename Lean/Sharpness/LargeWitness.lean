import Sharpness.LargeProof

/-! Nonempty hypotheses for the half-mass theorem at its first dimension.
Normalize a feasible function from the radial smooth bump construction,
then subtract it from its Fourier transform. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Function
open scoped FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Mellin
open Packing HalfMass

private theorem normalized_test {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : 0 < Module.finrank ℝ V) {r : ℝ} (hr : 0 < r)
    {f : 𝓢(V, ℂ)} (h : Feasible f r) :
    ∃ s : ℝ, 0 < s ∧ ∃ F : 𝓢(V, ℂ), Feasible F s ∧ 𝓕 F 0 = F 0 := by
  let d := Module.finrank ℝ V
  let a : ℝ := ((𝓕 f 0).re / (f 0).re) ^ ((d : ℝ)⁻¹)
  have hpos := div_pos h.pos h.first_pos
  have ha : 0 < a := Real.rpow_pos_of_pos hpos _
  have haD : a ^ d = (𝓕 f 0).re / (f 0).re := Real.rpow_inv_natCast_pow hpos.le hd.ne'
  let F : 𝓢(V, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scale ha) f
  have hF (x : V) : F x = f (a • x) := rfl
  have hH (x : V) : 𝓕 F x = (a ^ d)⁻¹ • 𝓕 f (a⁻¹ • x) := rescale f ha x
  have hFi (x : V) : (𝓕 F x).im = 0 := by
    rw [hH, Complex.smul_im, h.realHat, smul_zero]
  have hvalid : Feasible F (r/a) := by
    refine ⟨?_, fun x => h.real _, hFi, ?_, ?_, ?_⟩
    · intro x y hxy
      rw [hF, hF]
      apply h.radial
      change ‖x‖ = ‖y‖ at hxy
      change ‖a • x‖ = ‖a • y‖
      rw [norm_smul, norm_smul, hxy]
    · rw [hH, smul_zero, Complex.smul_re, smul_eq_mul]
      exact mul_pos (inv_pos.mpr (pow_pos ha _)) h.pos
    · intro x
      rw [hH, Complex.smul_re, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _)) (h.nonneg _)
    · intro x hx
      rw [hF]
      apply h.tail
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_comm]
      exact (div_le_iff₀ ha).mp hx
  have hnorm : 𝓕 F 0 = F 0 := by
    apply Complex.ext
    · rw [hH, hF, smul_zero, smul_zero, Complex.smul_re, smul_eq_mul, haD, inv_div]
      exact div_mul_cancel₀ _ h.pos.ne'
    · rw [hFi, hvalid.real]
  exact ⟨_,div_pos hr ha,F,hvalid,hnorm⟩

theorem antieigenfunction_exists (n : ℕ) (hn : 0 < n) :
    ∃ g : 𝓢(Space n, ℂ), IsRadial (g : Space n → ℂ) ∧ (∀ x, (g x).im = 0) ∧
      g ≠ 0 ∧ 𝓕 g = -g ∧ g 0 = 0 := by
  let V := Space n
  have hd : 0 < Module.finrank ℝ V := by simpa [V,Space]
  obtain ⟨u,hu⟩ := feasible_exists V (show (0:ℝ) < 1 from one_pos)
  obtain ⟨r,hr,f,h,hn⟩ := normalized_test hd one_pos hu
  let g : 𝓢(V, ℂ) := 𝓕 f - f
  have g0 : g 0 = 0 := sub_eq_zero.mpr hn
  have eig : 𝓕 g = -g := by
    rw [show g = 𝓕 f - f from rfl, FourierTransform.fourier_sub, fourier_square h.radial, neg_sub]
  have gim (x : V) : (g x).im = 0 := by
    change (𝓕 f x - f x).im = 0
    rw [Complex.sub_im, h.realHat, h.real, sub_self]
  have gr : IsRadial (g : V → ℂ) := by
    intro x y hxy
    exact congrArg₂ (· - ·) (radial_fourier h.radial hxy) (h.radial hxy)
  have gn : g ≠ 0 := by
    intro heq
    have hff : 𝓕 f = f := sub_eq_zero.mp heq
    have hz : 𝓕 (f : V → ℂ) = (f : V → ℂ) := by rw [← SchwartzMap.fourier_coe, hff]
    have ho (x : V) (hx : r ≤ ‖x‖) : f x = 0 := by
      have hp := h.nonneg x
      rw [hff] at hp
      exact Complex.ext (le_antisymm (h.tail x hx) hp) (h.real x)
    have bad := compact_obstruction hd hr f.continuous hz ho
    exact h.pos.ne' (by rw [hn, bad, Complex.zero_re])
  exact ⟨g,gr,gim,gn,eig,g0⟩

theorem mass_witness_1000 :
    ∃ g : 𝓢(Space 1000, ℂ), IsRadial (g : Space 1000 → ℂ) ∧ (∀ x, (g x).im = 0) ∧
      g ≠ 0 ∧ 𝓕 g = -g ∧ g 0 = 0 ∧
      (∫ x in Metric.ball (0:Space 1000) (Real.sqrt 90), ‖g x‖) < (∫ x, ‖g x‖) / 2 := by
  obtain ⟨g,gr,gi,gn,ge,g0⟩ := antieigenfunction_exists 1000 (by decide)
  have h : Strict (Space 1000) (Real.sqrt 90) :=
    strict_even (k := 500) le_rfl (by positivity) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  exact ⟨g,gr,gi,gn,ge,g0,h g gr gi gn ge g0⟩

#print axioms antieigenfunction_exists
#print axioms mass_witness_1000
end Sharpness.Mellin
