import Sharpness.LargeProduct
import Mathlib.Analysis.Complex.Hadamard

/-!
# A rational multiplier for the even-dimensional Mellin strip

Reflect each factor z + j/k across Re z = 1. The quotient has modulus
one there and cancels the gamma pole at zero on Re z = 0. A fourth
power centered at the requested imaginary coordinate makes the estimate
integrable. This avoids a Poisson-kernel evaluation with clipped data.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Sharpness.Mellin
open Complex.HadamardThreeLines Finset

def stripPoly (k : ℕ) (z : ℂ) := ∏ j ∈ range k, (z + ((j:ℝ)/k : ℝ))

private def loc (s : ℝ) (z : ℂ) : ℂ := 1 + (z - s*Complex.I) / 3

private def wt (s : ℝ) := 1 + s^2/18

private theorem wt_pos (s : ℝ) : 0 < wt s := by unfold wt; positivity

private theorem lin_sq (z : ℂ) (x : ℝ) :
    ‖z+x‖^2 = (z.re+x)^2 + z.im^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem refl_sq (z : ℂ) (x : ℝ) :
    ‖2-z+x‖^2 = (2-z.re+x)^2 + z.im^2 := by
  rw [lin_sq]
  simp

private theorem poly_pos (k : ℕ) {z : ℂ} (hz : 0 < z.re) : 0 < ‖stripPoly k z‖ := by
  rw [stripPoly,norm_prod]
  apply prod_pos
  intro j hj
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  rw [Complex.add_re,Complex.ofReal_re]
  positivity

private theorem poly_le (k : ℕ) {z : ℂ} (hz : z.re ≤ 1) :
    ‖stripPoly k z‖ ≤ ‖stripPoly k (2-z)‖ := by
  simp only [stripPoly,norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), lin_sq,refl_sq]
  have hp : 0 ≤ (j:ℝ)/k := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) hp]

private theorem poly_mid (k : ℕ) {z : ℂ} (hz : z.re = 1/2) :
    ‖stripPoly k (2-z)‖ * stripFactor k (1/2) ≤
      ‖stripPoly k z‖ * stripFactor k (3/2) := by
  simp only [stripPoly,norm_prod,stripFactor,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => ?_)
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,refl_sq,lin_sq,hz]
  have hp : 0 ≤ (j:ℝ)/k := by positivity
  have he := mul_nonneg (sq_nonneg z.im) (show 0 ≤ 2 + 2*((j:ℝ)/k) by positivity)
  linarith only [he]

private theorem poly_boundary {k : ℕ} (hk : 4 ≤ k) {z : ℂ} (hz : z.re = 0) :
    stripFactor k 2 * (1+z.im^2/9)^2 ≤ ‖stripPoly k (2-z)‖ := by
  let t := Real.sqrt (1+z.im^2/9)
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (by simp; positivity)
  have ht' : t^2 = 1+z.im^2/9 := Real.sq_sqrt (by positivity)
  rw [← ht',← pow_mul,stripPoly,norm_prod]
  have ha := stripFactor_pos k (show (0:ℝ) < 2 by norm_num)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hk) ha.le).trans ?_
  unfold stripFactor
  rw [show t^k = ∏ _ ∈ range k, t by simp,← prod_mul_distrib]
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  refine prod_le_prod₀ (fun _ _ => by positivity) (fun j hj => ?_)
  have hp : 0 ≤ (j:ℝ)/k := by positivity
  have hu : (j:ℝ)/k ≤ 1 := by
    have hpk : 0 < k := by omega
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (mem_range.mp hj).le
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _),mul_pow,ht',refl_sq,hz]
  have he := mul_le_mul_of_nonneg_right
    (show (2 + (j:ℝ)/k)^2 ≤ 9 by nlinarith) (sq_nonneg z.im)
  linarith only [he]

private theorem loc_sq (s : ℝ) (z : ℂ) :
    ‖loc s z‖^2 = (1+z.re/3)^2 + (z.im-s)^2/9 := by
  simp [loc,Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem loc_one (s : ℝ) {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖loc s z‖ := by
  rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _),loc_sq]
  nlinarith [sq_nonneg (z.im-s)]

private theorem loc_boundary (s : ℝ) {z : ℂ} (hz : z.re = 0) :
    wt s ≤ (1+z.im^2/9)*‖loc s z‖^2 := by
  rw [loc_sq,hz,wt]
  nlinarith only [sq_nonneg (2*z.im-s),mul_nonneg (sq_nonneg z.im) (sq_nonneg (z.im-s))]

private def shifted (k : ℕ) (s : ℝ) (Z : ℂ → ℂ) (z : ℂ) :=
  Z z * stripPoly k z / (stripPoly k (2-z) * loc s z^4)

private theorem den_pos (k : ℕ) (s : ℝ) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    0 < ‖stripPoly k (2-z)‖ * ‖loc s z‖^4 := by
  have h : z.re ≤ 1 := hz.2
  exact mul_pos (poly_pos _ (by simp; linarith))
    (pow_pos (lt_of_lt_of_le one_pos (loc_one _ hz.1)) _)

private theorem shifted_bound (k : ℕ) (s : ℝ) (Z : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) :
    ‖shifted k s Z z‖ ≤ ‖Z z‖ := by
  rw [shifted,norm_div,norm_mul,norm_mul,norm_pow,div_le_iff₀ (den_pos k s hz)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (poly_le k hz.2).trans (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (loc_one _ hz.1)))

private theorem shifted_differentiable (k : ℕ) (s : ℝ) {Z : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z (verticalClosedStrip 0 1)) :
    DiffContOnCl ℂ (shifted k s Z) (verticalStrip 0 1) := by
  have hcl : closure (verticalStrip 0 1) ⊆ verticalClosedStrip 0 1 :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have h : DifferentiableOn ℂ (shifted k s Z) (verticalClosedStrip 0 1) := by
    unfold shifted
    apply DifferentiableOn.fun_div
    · apply hZ.fun_mul
      unfold stripPoly
      exact DifferentiableOn.fun_finsetProd fun _ _ => by fun_prop
    · unfold stripPoly loc
      fun_prop
    · intro z hz
      apply norm_pos_iff.mp
      rw [norm_mul,norm_pow]
      exact den_pos k s hz
  exact (h.mono hcl).diffContOnCl

private theorem shifted_left {k : ℕ} (hk : 4 ≤ k) (s : ℝ) (Z : ℂ → ℂ)
    {z : ℂ} (hz : z.re = 0) (h : ‖Z z‖ * ‖stripPoly k z‖ ≤ stripBase^k) :
    ‖shifted k s Z z‖ ≤ (stripBase^k / stripFactor k 2) / (wt s)^2 := by
  have hp := stripFactor_pos k (show (0:ℝ) < 2 by norm_num)
  have hw := wt_pos s
  have hb := stripBase_pos
  rw [shifted,norm_div,norm_mul,norm_mul,norm_pow,div_div]
  have hd : stripFactor k 2 * wt s ^2 ≤ ‖stripPoly k (2-z)‖ * ‖loc s z‖^4 := by
    calc
      _ ≤ stripFactor k 2 * ((1+z.im^2/9)*‖loc s z‖^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le (loc_boundary s hz) _) hp.le
      _ = stripFactor k 2 * (1+z.im^2/9)^2 * ‖loc s z‖^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (poly_boundary hk hz) (by positivity)
  exact div_le_div₀ (by positivity) h (by positivity) hd

/-- Center-line estimate from the two boundary norms. The left hypothesis
is the cancelled Mellin equation, so it applies at z = 0 as well. -/
theorem large_strip {k : ℕ} (hk : 500 ≤ k) (Z : ℂ → ℂ)
    (hZ : DifferentiableOn ℂ Z (verticalClosedStrip 0 1))
    (hB : BddAbove ((norm ∘ Z) '' verticalClosedStrip 0 1))
    (h0 : ∀ z : ℂ, z.re = 0 → ‖Z z‖ * ‖stripPoly k z‖ ≤ stripBase^k)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖Z z‖ ≤ 1)
    (z : ℂ) (hz : z.re = 1/2) :
    ‖Z z‖ ≤ (1/16:ℝ) / (1+z.im^2/18) := by
  let s := z.im
  have hz' : z ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ z.re ∧ z.re ≤ 1
    rw [hz]
    norm_num
  have hB' : BddAbove ((norm ∘ shifted k s Z) '' verticalClosedStrip 0 1) := by
    obtain ⟨C,hC⟩ := hB
    refine ⟨C,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (shifted_bound k s Z hw).trans (hC ⟨w,hw,rfl⟩)
  have h₀ (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {0}) :
      ‖shifted k s Z w‖ ≤ stripBase^k / stripFactor k 2 / (wt s)^2 :=
    shifted_left (by omega) s Z hw (h0 w hw)
  have h₁ (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {1}) : ‖shifted k s Z w‖ ≤ 1 := by
    change w.re = 1 at hw
    exact (shifted_bound k s Z (z := w) ⟨zero_le_one.trans hw.ge, hw.le⟩).trans (h1 w hw)
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' _ hz'
    (shifted_differentiable k s hZ) hB' h₀ h₁
  rw [hz, show (1:ℝ)-1/2 = 1/2 by norm_num, Real.one_rpow, mul_one,
    ← Real.sqrt_eq_rpow] at h
  have ha := stripFactor_pos k (show (0:ℝ) < 3/2 by norm_num)
  have hb := stripFactor_pos k (show (0:ℝ) < 1/2 by norm_num)
  have hc := stripFactor_pos k (show (0:ℝ) < 2 by norm_num)
  have hd := stripBase_pos
  have hw := wt_pos s
  have hm : ‖shifted k s Z z‖ * wt s * (stripFactor k (3/2)/stripFactor k (1/2)) ≤ 1/32 := by
    refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
    rw [mul_pow,mul_pow]
    have hs : ‖shifted k s Z z‖^2 * wt s ^2 ≤ stripBase^k / stripFactor k 2 := by
      rw [← le_div_iff₀ (by positivity)]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    exact le_trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (strip_product_bound hk)
  have hloc : ‖loc s z‖^4 ≤ 2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,loc_sq,hz]
    norm_num [s]
  have hl : ‖Z z‖ ≤ ‖shifted k s Z z‖ *
      (stripFactor k (3/2)/stripFactor k (1/2)) * 2 := by
    have hp := poly_pos k (z := z) (by rw [hz]; norm_num)
    have he := den_pos k s hz'
    have hm' : ‖stripPoly k (2-z)‖ ≤
        ‖stripPoly k z‖ * (stripFactor k (3/2)/stripFactor k (1/2)) := by
      rw [← mul_div_assoc, le_div_iff₀ hb]
      exact poly_mid k hz
    rw [shifted,norm_div,norm_mul,norm_mul,norm_pow,div_mul_eq_mul_div,
      div_mul_eq_mul_div,le_div_iff₀ he]
    calc
      _ ≤ ‖Z z‖ * ((‖stripPoly k z‖ * (stripFactor k (3/2)/stripFactor k (1/2)))*2) := by
        gcongr
      _ = _ := by ring
  change ‖Z z‖ ≤ (1/16:ℝ) / wt s
  rw [le_div_iff₀ hw]
  linarith only [mul_le_mul_of_nonneg_right hl hw.le,hm]

#print axioms large_strip

end Sharpness.Mellin
