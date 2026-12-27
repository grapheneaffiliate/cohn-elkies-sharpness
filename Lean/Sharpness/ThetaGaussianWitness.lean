import Sharpness.ThetaGaussian

/-! At the inversion fixed point, the shifted series is strictly positive.
Dropping the minus sign in its transformation law is impossible. -/
set_option autoImplicit false
open Complex
open scoped Real
noncomputable section
namespace Sharpness.ThetaGaussian
open ThetaFour

theorem C_positive : 0 < (C I).re := by
  let g (x : Z4) := Real.exp (-π * (blockWeight true x:ℝ))
  have he : term true I = fun x => (g x:ℂ) := by
    funext x
    rw [term,mul_assoc (π:ℂ) I I,I_mul_I]
    simp [g,Complex.ofReal_exp]
  have hs := C_summable (z:=I) (by simp)
  rw [he] at hs
  have hg : Summable g := Complex.summable_ofReal.mp hs
  rw [C,he,← Complex.ofReal_tsum,Complex.ofReal_re]
  exact hg.tsum_pos (fun x => (Real.exp_pos _).le) (0:Z4) (Real.exp_pos _)

theorem fixed_point : C I = B I := by
  have he : -1 / I = I := (div_eq_iff I_ne_zero).mpr I_mul_I.symm
  simpa only [he,I_sq,neg_neg,one_mul] using C_inv (z:=I) (by simp)

theorem reject_wrong_sign : C (-1 / I) ≠ I^2 * B I := by
  intro h
  rw [C_inv (z:=I) (by simp),I_sq,neg_neg,one_mul,neg_one_mul,← fixed_point] at h
  have h' := congrArg Complex.re h
  rw [Complex.neg_re] at h'
  linarith only [C_positive,h']

#print axioms C_positive
#print axioms fixed_point
#print axioms reject_wrong_sign
end Sharpness.ThetaGaussian
