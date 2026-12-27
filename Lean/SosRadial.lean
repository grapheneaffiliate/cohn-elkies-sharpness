import SosEuler

/-! Euler derivatives and the initial Gaussian Fourier identity. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open scoped Real SchwartzMap FourierTransform RealInnerProductSpace
open SchwartzMap LineDeriv FourierTransform
variable {d : ℕ}

theorem rad_line (x : Space d) (t : ℝ) :
    rad (x + t • x) = (1+t)^2 * rad x := by
  rw [show x + t • x = (1+t) • x by rw [add_smul,one_smul],rad,rad,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem euler_profile (f : 𝓢(Space d, ℂ)) (g : ℝ → ℝ) (x : Space d)
    (hf : ∀ y, f y = (g (rad y):ℂ)) {z : ℝ} (h : HasDerivAt g z (rad x)) :
    euler f x = ((z * (2*rad x):ℝ):ℂ) := by
  let t : ℝ → ℝ := fun a => rad (x + a • x)
  have ht : HasDerivAt t (2*rad x) 0 := by
    unfold t
    simp_rw [rad_line]
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow 2).mul_const (rad x))
  have hh : HasDerivAt g z (t 0) := by simpa [t] using h
  have hs : HasLineDerivAt ℝ (⇑f) ((z * (2*rad x):ℝ):ℂ) x x := by
    change HasDerivAt (fun u : ℝ => f (x + u • x)) _ 0
    simp_rw [hf]
    exact (hh.comp 0 ht).ofReal_comp
  rw [euler_apply]
  exact ((f.hasFDerivAt x).hasLineDerivAt x).unique hs

def gm (d k : ℕ) : 𝓢(Space d, ℂ) :=
  gaussianTimes (fun x => ((rad x ^ k:ℝ):ℂ))
    (Complex.ofRealCLM.hasTemperateGrowth.comp (rad_temperate.pow k))

theorem gm_apply (d k : ℕ) (x : Space d) :
    gm d k x = ((Real.exp (-rad x)*rad x^k:ℝ):ℂ) := by
  change Real.exp (-rad x) • ((rad x ^ k:ℝ):ℂ) = _
  rw [Complex.real_smul,Complex.ofReal_mul]

theorem gm_zero (d : ℕ) (x : Space d) :
    𝓕 (gm d 0) x = ((Real.exp (-rad x):ℝ):ℂ) := by
  have hg : ⇑(gm d 0) = fun v => Complex.exp (-(π:ℂ) * ↑‖v‖ ^ 2) := by
    funext v
    rw [gm_apply,pow_zero,mul_one,Complex.ofReal_exp,rad]
    push_cast
    ring_nf
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hu : 0 < (π:ℂ).re := Real.pi_pos
  rw [SchwartzMap.fourier_coe,hg,fourier_gaussian_innerProductSpace hu,div_self hp,
    Complex.one_cpow,one_mul,Complex.ofReal_exp,rad]
  push_cast
  congr 1
  field_simp

theorem gm_euler (d k : ℕ) :
    euler (gm d k) = (2*(k:ℂ)) • gm d k - (2:ℂ) • gm d (k+1) := by
  apply SchwartzMap.ext
  intro x
  have h := ((hasDerivAt_id' (rad x)).neg.exp).fun_mul ((hasDerivAt_id' (rad x)).pow k)
  rw [euler_profile (gm d k) (fun t => Real.exp (-t)*t^k) x (gm_apply d k) h]
  rw [_root_.sub_apply,smul_apply,smul_apply,gm_apply,gm_apply]
  simp only [Pi.neg_apply,Pi.pow_apply,smul_eq_mul]
  push_cast
  cases k with
  | zero => norm_num;ring
  | succ n => simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ];ring

#print axioms gm_euler
#print axioms gm_zero
end Sharpness.Packing.CdLS
