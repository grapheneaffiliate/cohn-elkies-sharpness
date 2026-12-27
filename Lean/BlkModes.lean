import DilEndpoint
import Mathlib.Analysis.Fourier.AddCircle

/-! The lowest nonconstant periodic Fourier mode supplies the sharp constant. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G : ℝ → ℝ}


def freq (a : ℝ) := 2*π/a

theorem freq_pos (ha : 0 < a) : 0 < freq a := by unfold freq;positivity

theorem freq_lt (ha : 0 < a) (hab : a < b) : freq b < freq a :=
  div_lt_div_of_pos_left (by positivity) ha hab

theorem coeff_ineq {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) (hab : a < b)
    (he : f b = f a) (hz : (∫ x in a..b, f x) = 0) (n : ℤ) :
    freq (b-a) * ‖AddCircle.fourierCoeffOn hab f n‖ ≤ ‖AddCircle.fourierCoeffOn hab g n‖ := by
  by_cases hn : n = 0
  · subst n
    have hh : AddCircle.fourierCoeffOn hab f 0 = 0 := by
      rw [AddCircle.fourierCoeffOn_eq_integral]
      simp only [neg_zero,AddCircle.fourier_zero,one_smul,hz,smul_zero]
    rw [hh,norm_zero,mul_zero]
    exact norm_nonneg _
  have hv := AddCircle.fourierCoeffOn_of_hasDerivAt_Ioo hab hn hf.continuousOn
    (fun x _ => hd x) (hg.intervalIntegrable _ _)
  have hn' : 1 ≤ ‖(n:ℂ)‖ := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    have h : 0 < |n| := abs_pos.mpr hn
    exact_mod_cast (show 1 ≤ |n| by omega)
  have hb := sub_pos.mpr hab
  rw [hv,he,sub_self,mul_zero,zero_sub,← Complex.ofReal_sub,norm_mul,norm_neg,
    norm_mul,norm_div,norm_one,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,
    Complex.norm_I,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,abs_of_pos hb,mul_one]
  unfold freq
  have hp : 0 < ‖(n:ℂ)‖ := one_pos.trans_le hn'
  field_simp
  nlinarith [norm_nonneg (AddCircle.fourierCoeffOn hab g n)]

#print axioms freq_pos
#print axioms freq_lt
#print axioms coeff_ineq
end Sharpness.Packing.Clamp
