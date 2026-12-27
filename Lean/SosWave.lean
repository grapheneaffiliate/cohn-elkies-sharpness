import SosMono
import SosLink

/-! Fourier transport of the degree-47 certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open scoped Real SchwartzMap FourierTransform RealInnerProductSpace
open SchwartzMap LineDeriv FourierTransform
variable {d : ℕ}

open Finset Function HalfMass
variable {p q : Row}

def spectrum (d : ℕ) (q : Row) : 𝓢(Space d, ℂ) :=
  ∑ j ∈ range 48, ((rho:ℂ)*(ent q j:ℂ)) • gm d j
def wave (d : ℕ) (q : Row) : 𝓢(Space d, ℂ) := 𝓕 (spectrum d q)

theorem rad_nonneg (x : Space d) : 0 ≤ rad x := by unfold rad;positivity

theorem spectrum_value (d : ℕ) (q : Row) (x : Space d) :
    spectrum d q x = ((Real.exp (-rad x) * iR rho * spVal iR q (rad x):ℝ):ℂ) := by
  rw [spectrum,_root_.sum_apply,spVal,real_runSum,mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_apply,smul_eq_mul,gm_apply,real_rpow]
  unfold iR
  push_cast
  ring

theorem spectrum_radial (d : ℕ) (q : Row) : IsRadial (spectrum d q : Space d → ℂ) := by
  intro x y hxy
  change ‖x‖ = ‖y‖ at hxy
  rw [spectrum_value,spectrum_value,rad,rad,hxy]

theorem wave_value (d : ℕ) (q : Row) (x : Space d) :
    wave d q x = ((Real.exp (-rad x) * phVal iR d q (rad x):ℝ):ℂ) := by
  rw [wave,spectrum,fourier_sum,_root_.sum_apply,phVal,real_runSum,mul_sum,
    Complex.ofReal_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hρ : (rho:ℂ) = 2^(47-j) * 2^j := by
    rw [← pow_add,show 47-j+j=47 by omega,rho]
    norm_num
  rw [fourier_smul,smul_apply,smul_eq_mul,fm,hρ]
  unfold iR
  push_cast
  field_simp

theorem wave_hat (d : ℕ) (q : Row) (x : Space d) :
    𝓕 (wave d q) x = ((Real.exp (-rad x) * iR rho * spVal iR q (rad x):ℝ):ℂ) := by
  rw [wave,HalfMass.fourier_square (spectrum_radial d q),spectrum_value]

theorem wave_zero (d : ℕ) (q : Row) :
    (𝓕 (wave d q) 0).re = iR rho * iR (ent q 0) := by
  rw [wave_hat,Complex.ofReal_re]
  simp [rad,sp_zero]

theorem wave_real (h : dualOk d q p = true) (x : Space d) :
    (wave d q x).re = Real.exp (-rad x) * eval iR (rad x) p := by
  rw [wave_value,Complex.ofReal_re,phys_eq h (rad_nonneg _)]

theorem wave_feasible {H : ℝ} (hs : ∀ u, 0 ≤ u → 0 ≤ spVal iR q u)
    (ho : 0 < iR (ent q 0)) (h : dualOk d q p = true)
    (ht : ∀ x : Space d, H ≤ ‖x‖ → eval iR (rad x) p ≤ 0) : Feasible (wave d q) H := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y hxy
    change ‖x‖ = ‖y‖ at hxy
    rw [wave_value,wave_value,rad,rad,hxy]
  · intro x
    rw [wave_value,Complex.ofReal_im]
  · intro x
    rw [wave_hat,Complex.ofReal_im]
  · rw [wave_zero]
    exact mul_pos rho_pos ho
  · intro x
    rw [wave_hat,Complex.ofReal_re]
    exact mul_nonneg (mul_pos (Real.exp_pos _) rho_pos).le (hs _ (rad_nonneg x))
  · intro x hx
    rw [wave_real h]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (ht x hx)

#print axioms wave_real
#print axioms wave_feasible
end Sharpness.Packing.CdLS
