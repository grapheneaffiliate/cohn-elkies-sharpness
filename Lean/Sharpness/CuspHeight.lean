import Sharpness.CuspTailExp
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Analysis.Real.Pi.Bounds
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
open UpperHalfPlane ModularForm ModularGroup
open scoped Real MatrixGroups Manifold
namespace Sharpness.Cusp
variable {h : ℕ} (F : CuspForm 𝒮ℒ ((2*h:ℕ):ℤ))

def heightValue (τ : ℍ) : ℝ := ‖F τ‖ * τ.im ^ h
def heightSup : ℝ := ⨆ τ : ℍ, heightValue F τ

theorem heights_bdd : BddAbove (Set.range (heightValue F)) := by
  obtain ⟨C,hC⟩ := CuspFormClass.exists_bound F
  refine ⟨C,?_⟩
  rintro _ ⟨τ,rfl⟩
  have ht := hC τ
  rw [show (((↑(2*h : ℕ) : ℤ) : ℝ)/2) = (h:ℝ) by push_cast; ring,
    Real.rpow_natCast] at ht
  exact (le_div_iff₀ (pow_pos τ.im_pos _)).mp ht

theorem height_le (τ : ℍ) : heightValue F τ ≤ heightSup F :=
  le_ciSup (heights_bdd F) τ

theorem height_nonneg : 0 ≤ heightSup F :=
  le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg UpperHalfPlane.I.im_pos.le _)) (height_le F .I)

def qnorm (n : ℕ) : ℝ := ‖(qExpansion 1 F).coeff n‖

theorem qnorm_zero : qnorm F 0 = 0 := by
  rw [qnorm,CuspFormClass.qExpansion_coeff_zero F one_pos one_mem_strictPeriods_SL,norm_zero]

theorem height_control (n : ℕ) (t : ℝ) (ht : 0 < t) :
    term h (qnorm F) (2*π*t) n ≤ heightSup F := by
  let c : ℝ := (Real.exp (-2*π*t))⁻¹ ^ n * (heightSup F / t^h)
  have hb : qnorm F n ≤ c := by
    rw [qnorm,ModularFormClass.qExpansion_coeff_eq_intervalIntegral F
      one_pos one_mem_strictPeriods_SL n ht,Complex.ofReal_one,div_one,one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) ?_).trans (by simp)
    intro x _
    let τ : ℍ := ⟨(x:ℂ)+t*Complex.I,by simpa using ht⟩
    have he : τ.im = t := by simp [τ]
    have hh : ‖F τ‖ ≤ heightSup F / t^h := by
      apply (le_div_iff₀ (by positivity : 0 < t^h)).mpr
      simpa only [heightValue,he] using height_le F τ
    change ‖(1 / Function.Periodic.qParam 1 (x+t*Complex.I)^n) * F τ‖ ≤ c
    rw [norm_mul,norm_div,norm_one,norm_pow,Function.Periodic.norm_qParam]
    rw [show ((x:ℂ)+t*Complex.I).im=t by simp, div_one,one_div]
    unfold c
    rw [inv_pow]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  rw [term,abs_of_nonneg (show 0 ≤ qnorm F n from norm_nonneg _),
    mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*π ≠ 0)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (pow_pos ht _).le) (Real.exp_pos _).le).trans_eq ?_
  unfold c
  rw [← Real.exp_neg,← Real.exp_natCast_mul]
  have ha : (n:ℝ) * -(-2*π*t) = -(-(n:ℝ)*(2*π*t)) := by ring
  rw [ha, Real.exp_neg]
  field_simp

theorem cusp_coeff (hh : 0 < h) : CoeffBound h (qnorm F) (heightSup F) := by
  apply coeff_of_term_bound hh
  intro n _ y hy
  have h₁ := height_control F n (y/(2*π)) (by positivity)
  rwa [mul_div_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0)] at h₁

#print axioms heights_bdd
#print axioms qnorm_zero
#print axioms height_nonneg
#print axioms height_control
#print axioms cusp_coeff
end Sharpness.Cusp
