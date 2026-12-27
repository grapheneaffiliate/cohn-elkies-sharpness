import SosRadial
import SosRaise

/-! Fourier transform of every radial monomial times the Gaussian. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open scoped Real SchwartzMap FourierTransform RealInnerProductSpace
open SchwartzMap LineDeriv FourierTransform
variable {d : ℕ}

theorem fm_step (d k : ℕ) (x : Space d) :
    2 * 𝓕 (gm d (k+1)) x =
      ((d:ℂ)+2*k)*𝓕 (gm d k) x + euler (𝓕 (gm d k)) x := by
  have h := euler_fourier (gm d k) x
  rw [gm_euler,fourier_sub,fourier_smul,fourier_smul,_root_.sub_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul] at h
  linear_combination -h

theorem fm (d k : ℕ) (x : Space d) :
    𝓕 (gm d k) x = ((Real.exp (-rad x)*eval iR (rad x) (lag d k)/2^k:ℝ):ℂ) := by
  induction k generalizing x with
  | zero => simpa [lag,eval_cons,eval_nil] using gm_zero d x
  | succ k ih =>
    obtain ⟨z,hz,he⟩ := lag_eval d k (rad x)
    have hd := ((((hasDerivAt_id' (rad x)).neg.exp).fun_mul hz).div_const ((2:ℝ)^k))
    have h := fm_step d k x
    rw [euler_profile (𝓕 (gm d k)) (fun t => Real.exp (-t)*eval iR t (lag d k)/2^k)
      x ih hd,ih] at h
    rw [he]
    simp only [Pi.neg_apply] at h
    push_cast at h ⊢
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    rw [h,pow_succ]
    field_simp
    ring

#print axioms fm_step
#print axioms fm
end Sharpness.Packing.CdLS
