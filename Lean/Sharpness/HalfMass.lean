import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Sharpness.Profiles

/-!
# From an interior mass estimate to the linear programming ratio

This file treats the Mellin half-mass estimate as an explicit hypothesis.
All integrals use the canonical volume and Fourier normalization.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Function Filter MeasureTheory Real
open scoped Topology FourierTransform RealInnerProductSpace SchwartzMap

namespace Sharpness.HalfMass

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem mass {g : V → ℂ} {R : ℝ} (hi : Integrable g) (hi0 : ∫ x, g x = 0)
    (hg : ∀ x, R ≤ ‖x‖ → (g x).im = 0 ∧ 0 ≤ (g x).re) :
    (∫ x, ‖g x‖) / 2 ≤ ∫ x in Metric.ball (0 : V) R, ‖g x‖ := by
  let s := Metric.ball (0 : V) R
  have hs : MeasurableSet s := measurableSet_ball
  have h1 : (∫ x in sᶜ, ‖g x‖) = (∫ x in sᶜ, g x).re := by
    refine Eq.trans ?_ (integral_re (hi.integrableOn (s := sᶜ)))
    apply setIntegral_congr_fun hs.compl
    intro x hx
    obtain ⟨him, hre⟩ := hg x (by simpa [s, Metric.mem_ball] using hx)
    change ‖g x‖ = (g x).re
    have eq : ((g x).re : ℂ) = g x := by simpa [him] using Complex.re_add_im (g x)
    conv_lhs => rw [← eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre]
  have h₂ := (Complex.re_le_norm (∫ x in sᶜ, g x))
  rw [← h1, setIntegral_compl hs hi, hi0, zero_sub, norm_neg, setIntegral_compl hs hi.norm] at h₂
  have ht := h₂.trans (norm_integral_le_integral_norm g)
  change _ ≤ ∫ x in s, ‖g x‖
  linarith

theorem compact_obstruction {f : V → ℂ} {R : ℝ}
    (hd : 0 < Module.finrank ℝ V) (hR : 0 < R)
    (hc : Continuous f) (hs : 𝓕 f = f) (ho : ∀ x, R ≤ ‖x‖ → f x = 0) : f 0 = 0 := by
  have : Nontrivial V := Module.finrank_pos_iff.mp hd
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    rw [show e = ‖u‖⁻¹ • u from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr hu)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have decay : GaussianDecay f 1 := by
    obtain ⟨x, _, hmax⟩ := (isCompact_closedBall (0 : V) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR.le⟩ hc.norm.continuousOn
    refine ⟨max 1 (‖f x‖ * Real.exp (R^2)), le_max_left _ _, ?_⟩
    intro y
    by_cases h : R ≤ ‖y‖
    · rw [ho _ h, norm_zero]
      positivity
    have hy : y ∈ Metric.closedBall (0 : V) R := by
      simpa [Metric.mem_closedBall] using (not_le.mp h).le
    calc
      ‖f y‖ ≤ ‖f x‖ := hmax hy
      _ = ‖f x‖ * Real.exp (R^2) * Real.exp (-1 * R^2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ _ := by
        apply mul_le_mul (le_max_right _ _) _ (Real.exp_pos _).le (by positivity)
        apply Real.exp_le_exp.mpr
        nlinarith [norm_nonneg y]
  have line := line_entire he hc (by norm_num : (0:ℝ) < 1) decay
  let L : ℝ → ℂ := fun t => fourierLine f e t
  have analytic : AnalyticOnNhd ℝ L Set.univ := by
    intro t _
    exact ((line.analyticAt (t:ℂ)).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt t)
  have hz : L =ᶠ[𝓝 (R+1)] fun _ => (0:ℂ) := by
    filter_upwards [lt_mem_nhds (show R < R+1 by linarith)] with t ht
    rw [show L t = fourierLine f e t from rfl, line_real, hs]
    exact ho _ (by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (hR.trans ht)]; exact ht.le)
  have eq := congrFun (analytic.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hz) 0
  simpa [L, line_real, hs] using eq

theorem rescale (f : V → ℂ) {a : ℝ} (ha : 0 < a) (w : V) :
    𝓕 (fun x : V => f (a • x)) w =
      (a ^ Module.finrank ℝ V)⁻¹ • 𝓕 f (a⁻¹ • w) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← Measure.integral_comp_smul_of_nonneg volume _
    a (hR := ha.le)]
  congr 1
  funext v
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- Only the negative Fourier eigenspace is needed. -/
def Strict (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (R : ℝ) : Prop :=
  ∀ g : 𝓢(V, ℂ), IsRadial (g : V → ℂ) → (∀ x, (g x).im = 0) →
    g ≠ 0 → 𝓕 g = -g → g 0 = 0 →
    (∫ x in Metric.ball (0 : V) R, ‖g x‖) < (∫ x, ‖g x‖) / 2

structure Feasible (f : 𝓢(V, ℂ)) (r : ℝ) : Prop where
  radial : IsRadial (f : V → ℂ)
  real : ∀ x, (f x).im = 0
  realHat : ∀ x, (𝓕 f x).im = 0
  pos : 0 < (𝓕 f 0).re
  nonneg : ∀ x, 0 ≤ (𝓕 f x).re
  tail : ∀ x, r ≤ ‖x‖ → (f x).re ≤ 0

theorem fourier_square {f : 𝓢(V, ℂ)} (h : IsRadial (f : V → ℂ)) :
    𝓕 (𝓕 f) = f := by
  apply SchwartzMap.ext
  intro x
  have heq := congrFun (f.continuous.fourierInv_fourier_eq f.integrable
    ((𝓕 f).integrable (μ := volume))) (-x)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, radial_even h] at heq
  exact heq

theorem integral_at_zero (f : 𝓢(V, ℂ)) : ∫ x, f x = 𝓕 f 0 := by
  change _ = 𝓕 (f : V → ℂ) 0
  simp [Real.fourier_eq']

theorem Feasible.first_pos {f : 𝓢(V, ℂ)} {r : ℝ} (h : Feasible f r) :
    0 < (f 0).re := by
  have hi := (𝓕 f).integrable (μ := (volume : Measure V))
  have hpos : 0 < ∫ x, (𝓕 f x).re := integral_pos_of_integrable_nonneg_ne_zero
    (Complex.continuous_re.comp (𝓕 f).continuous) hi.re h.nonneg h.pos.ne'
  have hr : (∫ x, (𝓕 f x).re) = (∫ x, 𝓕 f x).re := integral_re hi
  rwa [hr, integral_at_zero, fourier_square h.radial] at hpos

theorem normalized {R r : ℝ} (hd : 0 < Module.finrank ℝ V) (hr : 0 < r)
    (hM : Strict V R) {f : 𝓢(V, ℂ)} (h : Feasible f r) (hn : 𝓕 f 0 = f 0) :
    R < r := by
  by_contra! hlt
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
  have hi0 : ∫ x, g x = 0 := by
    rw [integral_at_zero, eig]
    change -(g 0) = 0
    simp [g0]
  apply (hM g gr gim gn eig g0).not_ge
  apply mass g.integrable hi0
  intro x hx
  exact ⟨gim x, by
    change 0 ≤ (𝓕 f x - f x).re
    rw [Complex.sub_re]
    exact sub_nonneg.mpr ((h.tail x (hlt.trans hx)).trans (h.nonneg x))⟩

noncomputable def scale {a : ℝ} (ha : 0 < a) : V ≃L[ℝ] V where
  toFun x := a • x
  invFun x := a⁻¹ • x
  left_inv x := inv_smul_smul₀ ha.ne' x
  right_inv x := smul_inv_smul₀ ha.ne' x
  map_add' x y := smul_add a x y
  map_smul' b x := smul_comm a b x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

/-- The strict mass inequality implies a strict bound for each individual
competitor. Passing to an infimum retains the weak inequality. -/
theorem ratio {R r : ℝ} (hd : 0 < Module.finrank ℝ V) (hR : 0 < R) (hr : 0 < r)
    (hM : Strict V R) {f : 𝓢(V, ℂ)} (h : Feasible f r) :
    (R / r) ^ Module.finrank ℝ V < (f 0).re / (𝓕 f 0).re := by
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
  have hcut := normalized hd (div_pos hr ha) hM hvalid hnorm
  have ht : R / r < a⁻¹ := by
    rw [div_lt_iff₀ hr, mul_comm, ← div_eq_mul_inv]
    exact hcut
  have hpow := pow_lt_pow_left₀ ht (div_pos hR hr).le (show d ≠ 0 from hd.ne')
  rwa [inv_pow, haD, inv_div] at hpow

def Ratios (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (r : ℝ) : Set ℝ :=
  {x | ∃ f : 𝓢(V, ℂ), Feasible f r ∧ x = (f 0).re / (𝓕 f 0).re}

theorem bound {R r : ℝ} (hd : 0 < Module.finrank ℝ V) (hR : 0 < R) (hr : 0 < r)
    (hM : Strict V R) (hn : (Ratios V r).Nonempty) :
    (R/r) ^ Module.finrank ℝ V ≤ sInf (Ratios V r) := by
  apply le_csInf hn
  rintro _ ⟨f, h, rfl⟩
  exact (ratio hd hR hr hM h).le


/-- At the Mellin radius, every normalized extremal cutoff from
dimension 1000 onward has a strict gap above one. -/
theorem exclusion (d : ℕ) (hd : Module.finrank ℝ V = d) (hbig : 1000 ≤ d)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hr2 : r^2 ≤ 2 * ((d/24+1 : ℕ) : ℝ)) (hR2 : R^2 = 9*(d:ℝ)/100)
    (hM : Strict V R) (hn : (Ratios V r).Nonempty) :
    1 < sInf (Ratios V r) := by
  have hd0 : 0 < Module.finrank ℝ V := by omega
  have hgap : (200 : ℝ) * ((d/24+1 : ℕ) : ℝ) < 9*(d:ℝ) := by
    exact_mod_cast (show 200 * (d/24+1) < 9*d by omega)
  have hlt : r < R := by
    have hsq : r^2 < R^2 := by linarith
    nlinarith
  apply lt_of_lt_of_le _ (bound hd0 hR hr hM hn)
  exact one_lt_pow₀ ((one_lt_div hr).mpr hlt) hd0.ne'

#print axioms exclusion
#print axioms mass
#print axioms compact_obstruction
#print axioms rescale
#print axioms fourier_square
#print axioms integral_at_zero
#print axioms Feasible.first_pos
#print axioms normalized
#print axioms ratio
#print axioms bound
end Sharpness.HalfMass
