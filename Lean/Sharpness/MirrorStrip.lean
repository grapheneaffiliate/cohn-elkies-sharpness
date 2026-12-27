import Sharpness.MirrorPoly
import Sharpness.MirrorZero

/-! The two reflected polynomials and a quadratic factor localized at the output height. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Mellin.Mirror
open Complex.HadamardThreeLines

def loc (s : ℝ) (z : ℂ) := (197/4 - (z-1/2-s*Complex.I)^2) / 49

theorem loc_bound (s : ℝ) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    1+(z.im-s)^2/49 ≤ ‖loc s z‖ := by
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  refine le_trans ?_ (Complex.re_le_norm _)
  norm_num [loc,sq,Complex.mul_re]
  nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]

theorem loc_one (s : ℝ) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    1 ≤ ‖loc s z‖ :=
  (le_add_of_nonneg_right (by positivity)).trans (loc_bound s hz)

theorem loc_center {z : ℂ} (hz : z.re = 1/2) : ‖loc z.im z‖ = 197/196 := by
  have e : z - 1/2 - z.im * Complex.I = 0 := by apply Complex.ext <;> simp [hz]
  norm_num [loc,e]

private theorem weight (s : ℝ) {z : ℂ} (hz : z.re = 0) :
    1+s^2/74 ≤ (1+z.im^2/25)*‖loc s z‖ := by
  have hv : z ∈ verticalClosedStrip 0 1 := ⟨hz.ge,hz.le.trans zero_le_one⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (loc_bound s hv) (by positivity))
  linarith only [sq_nonneg (74*z.im-25*s),mul_nonneg (sq_nonneg z.im) (sq_nonneg (z.im-s))]

def shifted (k : ℕ) (s : ℝ) (T : ℂ → ℂ) (z : ℂ) :=
  T z * H k z / (H k (2-z) * loc s z ^ 10)

private theorem positive (k : ℕ) (s : ℝ) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) :
    0 < ‖H k (2-z)‖ * ‖loc s z‖^10 := by
  have h : z.re ≤ 1 := hz.2
  exact mul_pos (Hpos _ (by simp;linarith))
    (pow_pos (lt_of_lt_of_le one_pos (loc_one _ hz)) _)

theorem shifted_bound (k : ℕ) (s : ℝ) (T : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) : ‖shifted k s T z‖ ≤ ‖T z‖ := by
  rw [shifted,norm_div,norm_mul,norm_mul,norm_pow,div_le_iff₀ (positive k s hz)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (H_le k hz.1 hz.2).trans (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (loc_one _ hz)))

private theorem shifted_diff (k : ℕ) (s : ℝ) {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (verticalClosedStrip 0 1)) :
    DiffContOnCl ℂ (shifted k s T) (verticalStrip 0 1) := by
  have hc : closure (verticalStrip 0 1) ⊆ verticalClosedStrip 0 1 :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  have hd : DifferentiableOn ℂ (shifted k s T) (verticalClosedStrip 0 1) := by
    unfold shifted
    apply DifferentiableOn.fun_div
    · apply hT.fun_mul
      unfold H stripPoly
      fun_prop
    · unfold H stripPoly loc
      fun_prop
    · intro z hz
      apply norm_pos_iff.mp
      rw [norm_mul,norm_pow]
      exact positive k s hz
  exact (hd.mono hc).diffContOnCl

private theorem shifted_left {k : ℕ} (hk : 20 ≤ k) (s : ℝ) {T : ℂ → ℂ} {B : ℝ}
    (hB : 0 < B) {z : ℂ} (hz : z.re = 0) (h : ‖T z‖ * ‖stripPoly k z‖ ≤ B^k) :
    ‖shifted k s T z‖ ≤ B^k / (stripFactor k 4 * (1+s^2/74)^10) := by
  have hc := Ppos k (z := 2-z) (by simp [hz])
  have hp := stripFactor_pos k (show (0:ℝ) < 4 by norm_num)
  have he : stripFactor k 4 * (1+s^2/74)^10 ≤
      ‖stripPoly k (2+(2-z))‖ * ‖loc s z‖^10 := by
    have hw := pow_le_pow_left₀ (by positivity) (weight s hz) 10
    rw [mul_pow] at hw
    apply (mul_le_mul_of_nonneg_left hw hp.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lower_boundary hk hz) (by positivity)
  rw [shifted,norm_div,norm_mul,norm_mul,norm_pow,H,H,norm_mul,norm_mul,
    equal_boundary k hz,← mul_assoc,mul_comm _ ‖stripPoly k (2-z)‖,
    mul_assoc ‖stripPoly k (2-z)‖,mul_div_mul_left _ _ hc.ne']
  exact div_le_div₀ (by positivity) h (by positivity) he

theorem three_lines {k : ℕ} (hk : 20 ≤ k) {B : ℝ} (hB : 0 < B) (T : ℂ → ℂ)
    (hT : DifferentiableOn ℂ T (verticalClosedStrip 0 1))
    (hb : BddAbove ((norm ∘ T) '' verticalClosedStrip 0 1))
    (h0 : ∀ z : ℂ, z.re = 0 → ‖T z‖ * ‖stripPoly k z‖ ≤ B^k)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖T z‖ ≤ 1)
    {z : ℂ} (hz : z.re = 1/2) :
    ‖shifted k z.im T z‖^2 ≤ B^k / (stripFactor k 4 * (1+z.im^2/74)^10) := by
  let s := z.im
  have hs : z ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ z.re ∧ z.re ≤ 1
    rw [hz];norm_num
  have hb' : BddAbove ((norm ∘ shifted k s T) '' verticalClosedStrip 0 1) := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨C,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (shifted_bound k s T hw).trans (hC ⟨w,hw,rfl⟩)
  have h₀ (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {0}) :
      ‖shifted k s T w‖ ≤ B^k / (stripFactor k 4 * (1+s^2/74)^10) :=
    shifted_left hk s hB hw (h0 w hw)
  have h₁ (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {1}) : ‖shifted k s T w‖ ≤ 1 := by
    change w.re = 1 at hw
    exact (shifted_bound k s T (z := w) ⟨zero_le_one.trans hw.ge, hw.le⟩).trans (h1 w hw)
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' _ hs
    (shifted_diff k s hT) hb' h₀ h₁
  rw [hz,show (1:ℝ)-1/2 = 1/2 by norm_num,Real.one_rpow,mul_one,← Real.sqrt_eq_rpow] at h
  have hp := stripFactor_pos k (show (0:ℝ) < 4 by norm_num)
  convert (pow_le_pow_left₀ (norm_nonneg _) h 2) using 1
  exact (Real.sq_sqrt (by positivity)).symm

#print axioms shifted_bound
#print axioms three_lines
end Sharpness.Mellin.Mirror
