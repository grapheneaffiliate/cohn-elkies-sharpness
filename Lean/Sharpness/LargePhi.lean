import Sharpness.LargePolar

/-! The scalar Gaussian reflection identity, including its normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Real Set
open scoped SchwartzMap FourierTransform RealInnerProductSpace
noncomputable section
namespace Sharpness.Mellin
open Packing ThetaPhase
variable {k : ℕ}

def phi (k : ℕ) (f : ℝ → ℂ) (t : ℝ) :=
  ∫ r in Ioi (0:ℝ), (r:ℂ)^(2*k-1:ℕ) * f r * Complex.exp (-((π:ℂ) * t) * (r:ℂ)^2)

theorem phi_polar (hk : 0 < k) (g : 𝓢(Space (2*k), ℂ)) (e : Space (2*k)) (he : ‖e‖ = 1)
    (hr : Function.IsRadial (g : Space (2*k) → ℂ)) (t : ℝ) :
    (∫ x, gaussian ((π:ℂ)*t) x * g x) = area k * phi k (fun r => g (r • e)) t := by
  have heq (x : Space (2*k)) : g (‖x‖ • e) = g x := hr (by simp [norm_smul,he])
  have h := polar_integral hk (fun r => Complex.exp (-((π:ℂ) * t) * (r:ℂ)^2) * g (r • e))
  simp only [heq,Complex.real_smul,Complex.ofReal_pow] at h
  simp only [gaussian]
  rw [h]
  congr 1
  unfold phi
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  ring

theorem gauss_transform {t : ℝ} (ht : 0 < t) (x : Space (2*k)) :
    𝓕 (gaussian ((π:ℂ)*t) : Space (2*k) → ℂ) x =
      ((t:ℂ)^k)⁻¹ * gaussian ((π:ℂ)*↑(1/t:ℝ)) x := by
  have hb : 0 < ((π:ℂ)*t).re := by simpa using mul_pos pi_pos ht
  have hd : (Module.finrank ℝ (Space (2*k)) / 2 : ℂ) = (k:ℂ) := by
    simp [Space]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold gaussian
  rw [fourier_gaussian_innerProductSpace hb,hd,Complex.cpow_natCast,
    show (π:ℂ) / ((π:ℂ) * t) = (t:ℂ)⁻¹ by field_simp,inv_pow]
  congr 2
  push_cast
  field_simp

theorem phi_identity (hk : 0 < k) (g : 𝓢(Space (2*k), ℂ)) (e : Space (2*k)) (he : ‖e‖ = 1)
    (hr : Function.IsRadial (g : Space (2*k) → ℂ)) (hg : 𝓕 g = -g)
    {t : ℝ} (ht : 0 < t) :
    phi k (fun r => g (r • e)) t = -((t:ℂ)^k)⁻¹ * phi k (fun r => g (r • e)) (1/t) := by
  have hb : 0 < ((π:ℂ)*t).re := by simpa using mul_pos pi_pos ht
  let u := (gaussian ((π:ℂ)*t) : Space (2*k) → ℂ)
  have h : (∫ x, 𝓕 u x * g x) = ∫ x, u x * 𝓕 g x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (Space (2*k)))
      continuous_fourierChar continuous_inner (Packing.gaussian_integrable (2*k) _ hb) g.integrable
  simp only [u,hg,gauss_transform ht,neg_apply,mul_neg,mul_assoc,integral_neg,
    integral_const_mul,phi_polar hk g e he hr] at h
  apply mul_left_cancel₀ (show (area k : ℂ) ≠ 0 by exact_mod_cast (area_pos hk).ne')
  linear_combination h

#print axioms phi_polar
#print axioms gauss_transform
#print axioms phi_identity
end Sharpness.Mellin
