import LpoTest

/-! The integrable optimum at unit number density gives a minimizer at every scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

def quotients (d : ℕ) (r : ℝ) : Set ℝ :=
  {x | ∃ f : Space d → ℂ, Test r f ∧ (f 0).re / (𝓕 f 0).re = x}

def optimum (d : ℕ) (r : ℝ) : ℝ := sInf (quotients d r)

theorem attained (hd : 0 < d) (hr : 0 < r) :
    LP d r ∈ quotients d r := by
  obtain ⟨f,h⟩ := unit_optimizer hd
  let a := unitRadius d / r
  have ha : 0 < a := div_pos (unitRadius_pos d) hr
  let F := fun x : Space d => f (a • x)
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hH (x : Space d) : 𝓕 F x = (a ^ d)⁻¹ • 𝓕 f (a⁻¹ • x) := by
    have hR := rescale f ha x
    rw [hdim] at hR
    exact hR
  have hor : F 0 = 1 := by simp [F,h.origin]
  have hhor : (𝓕 F 0).re = (a^d)⁻¹ := by
    rw [hH,smul_zero,h.originHat,Complex.smul_re,smul_eq_mul,Complex.one_re,mul_one]
  refine ⟨F,⟨h.cont.comp (show Continuous (fun x : Space d => a • x) by fun_prop),?_,fun x => h.real _,
    ?_,by rw [hhor]; exact inv_pos.mpr (pow_pos ha _),?_,?_⟩,?_⟩
  · exact (integrable_comp_smul_iff volume f ha.ne').mpr h.int
  · intro x
    rw [hH,Complex.smul_im,h.realHat,smul_zero]
  · intro x
    rw [hH,Complex.smul_re,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _)) (h.nonneg _)
  · intro x hx
    apply h.tail
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact (div_mul_cancel₀ _ hr.ne').symm.trans_le (mul_le_mul_of_nonneg_left hx ha.le)
  rw [hor,hhor,Complex.one_re,one_div,inv_inv,lp_eq_pow d hd r hr]

#print axioms attained

end Sharpness.Packing.Extension
