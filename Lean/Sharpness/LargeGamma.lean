import Sharpness.LargePhi
import Sharpness.LargeGammaKernel

/-! The Gaussian reciprocity identity on the Mellin strip. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Sharpness.Mellin
open MeasureTheory Set
open scoped Real

variable {k : ℕ}

theorem phi_mellin_symmetry (f : ℝ → ℂ)
    (hΦ : ∀ t : ℝ, 0 < t → phi k f t = -((t:ℂ)^k)⁻¹ * phi k f (1/t)) (s : ℂ) :
    mellin (phi k f) s = -mellin (phi k f) ((k:ℂ)-s) := by
  calc
    _ = mellin (fun t : ℝ => (-1 : ℂ) •
          ((t:ℂ)^(-(k:ℂ)) • phi k f t⁻¹)) s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [hΦ t ht,one_div,Complex.cpow_neg,Complex.cpow_natCast]
      simp only [smul_eq_mul,neg_mul,one_mul]
    _ = _ := by
      rw [mellin_const_smul,mellin_cpow_smul,mellin_comp_inv,
        show -(s + -(k:ℂ)) = k-s by ring]
      exact neg_one_smul ℂ _

theorem phi_mellin (hk : 0 < k) {f : ℝ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.re → MellinConvergent f w)
    {s : ℂ} (hs : 0 < s.re) (hs' : s.re < k) :
    mellin (phi k f) s = (π:ℂ)^(-s) * Complex.Gamma s * mellin f (2*(k:ℂ)-2*s) := by
  rw [← gauss_fubini hk hf hs hs']
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t _
  dsimp only
  rw [smul_eq_mul,phi,← integral_const_mul]
  rfl

private theorem pi_cancel (u v a b : ℂ)
    (h : (π:ℂ)^(-u)*a = -((π:ℂ)^(-v)*b)) :
    a = -(π:ℂ)^(u-v) * b := by
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he := congrArg (fun w => (π:ℂ)^u * w) h
  rw [← mul_assoc,mul_neg,← mul_assoc,← Complex.cpow_add _ _ hp,add_neg_cancel,
    Complex.cpow_zero,one_mul,← Complex.cpow_add _ _ hp,← sub_eq_add_neg,← neg_mul] at he
  exact he

theorem gamma_reflect (hk : 0 < k) (f : ℝ → ℂ)
    (hf : ∀ s : ℂ, 0 < s.re → MellinConvergent f s)
    (hΦ : ∀ t : ℝ, 0 < t → phi k f t = -((t:ℂ)^k)⁻¹ * phi k f (1/t))
    {z : ℂ} (hz : 0 < z.re) (hz' : z.re < 1) :
    Complex.Gamma (k*(1-z)) * mellin f (2*k*z) =
      -(π:ℂ)^(k-2*k*z) * Complex.Gamma (k*z) * mellin f (2*k*(1-z)) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have h₁ : 0 < ((k:ℂ)*z).re := by simpa using mul_pos hp hz
  have h₂ : ((k:ℂ)*z).re < k := by simpa using mul_lt_of_lt_one_right hp hz'
  have h₃ : 0 < ((k:ℂ)*(1-z)).re := by simpa using mul_pos hp (sub_pos.mpr hz')
  have h₄ : ((k:ℂ)*(1-z)).re < k := by
    simpa using mul_lt_of_lt_one_right hp (sub_lt_self 1 hz)
  have h := phi_mellin_symmetry f hΦ (k*(1-z))
  rw [show (k:ℂ)-k*(1-z) = k*z by ring,phi_mellin hk hf h₃ h₄,phi_mellin hk hf h₁ h₂,
    show 2*(k:ℂ)-2*(k*(1-z)) = 2*k*z by ring,
    show 2*(k:ℂ)-2*(k*z) = 2*k*(1-z) by ring] at h
  simp only [mul_assoc _ (Complex.Gamma _) _] at h ⊢
  rw [show (k:ℂ)-2*k*z = k*(1-z)-k*z by ring]
  exact pi_cancel _ _ _ _ h

#print axioms phi_mellin_symmetry
#print axioms phi_mellin
#print axioms gamma_reflect

end Sharpness.Mellin
