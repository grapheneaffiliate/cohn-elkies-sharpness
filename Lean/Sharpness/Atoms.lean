import Sharpness.Radial
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Fourier transforms of the Gaussian sine family in arbitrary dimension

The two exponential summands interchange under the Fourier transform.
Their prefactors have norm one, with a phase depending on the dimension.
-/

set_option autoImplicit false
open Real MeasureTheory
open scoped FourierTransform

namespace Sharpness

noncomputable def plus (k δ : ℝ) := (k : ℂ) + ((π * δ : ℝ) : ℂ) * Complex.I
noncomputable def minus (k δ : ℝ) := (k : ℂ) - ((π * δ : ℝ) : ℂ) * Complex.I

theorem plus_times_minus {k δ : ℝ} (h : k ^ 2 + (π * δ) ^ 2 = π ^ 2) :
    plus k δ * minus k δ = (π : ℂ) ^ 2 := by
  have h' := congrArg Complex.ofReal h
  rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow] at h'
  rw [plus, minus, ← sq_sub_sq, mul_pow, Complex.I_sq]
  linear_combination h'

theorem norm_plus_minus {k δ : ℝ} (h : k ^ 2 + (π * δ) ^ 2 = π ^ 2) :
    ‖plus k δ‖ = π ∧ ‖minus k δ‖ = π := by
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) pi_pos.le).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [plus, pow_two] using h
  · apply (sq_eq_sq₀ (norm_nonneg _) pi_pos.le).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [minus, pow_two] using h

noncomputable def factor (n : ℕ) (b : ℂ) :=
  ((π : ℂ) / b) ^ (n / 2 : ℂ)

theorem norm_factor {b : ℂ} (h : ‖b‖ = π) (n : ℕ) : ‖factor n b‖ = 1 := by
  rw [factor, show (n / 2 : ℂ) = ↑(n / 2 : ℝ) by push_cast; rfl,
    Complex.norm_cpow_real, norm_div, h, Complex.norm_of_nonneg pi_pos.le, div_self pi_pos.ne',
    Real.one_rpow]

variable {V : Type*} [NormedAddCommGroup V]

noncomputable def gaussianAtom (b : ℂ) (x : V) := Complex.exp (-b * ((‖x‖ ^ 2 : ℝ) : ℂ))

noncomputable def wave (k δ : ℝ) (x : V) := sine k δ ((‖x‖ ^ 2 : ℝ) : ℂ)

theorem norm_gaussianAtom (b : ℂ) (x : V) : ‖gaussianAtom b x‖ = Real.exp (-b.re * ‖x‖ ^ 2) := by
  rw [gaussianAtom, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.ofReal_re, Complex.neg_re]

theorem wave_split (k δ : ℝ) (x : V) :
    wave k δ x = (gaussianAtom (plus k δ) x - gaussianAtom (minus k δ) x) * (Complex.I / 2) := by
  rw [wave, sine, Complex.sin, ← mul_div_assoc, ← mul_assoc, mul_sub,
    ← Complex.exp_add, ← Complex.exp_add, gaussianAtom, gaussianAtom, plus, minus]
  ring_nf

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gaussianAtom_integrable {b : ℂ} (hb : 0 < b.re) : Integrable (gaussianAtom b : V → ℂ) := by
  have h : GaussianDecay (gaussianAtom b : V → ℂ) b.re :=
    ⟨1, le_rfl, fun x => by rw [norm_gaussianAtom, one_mul]⟩
  exact h.integrable hb (by unfold gaussianAtom; fun_prop)

theorem gaussianAtom_transform {b c : ℂ} (hb : 0 < b.re) (hc : b * c = (π : ℂ) ^ 2) (w : V) :
    𝓕 (gaussianAtom b : V → ℂ) w = factor (Module.finrank ℝ V) b * gaussianAtom c w := by
  have hn : b ≠ 0 := fun h => by simp [h] at hb
  unfold gaussianAtom
  simp only [Complex.ofReal_pow]
  rw [fourier_gaussian_innerProductSpace hb, factor, ← hc]
  congr 2
  field_simp

theorem fourier_diff_mul {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g)
    (a : ℂ) (w : V) :
    𝓕 (fun x => (f x - g x) * a) w = (𝓕 f w - 𝓕 g w) * a := by
  simp only [Real.fourier_eq, ← smul_mul_assoc, smul_sub]
  rw [integral_mul_const, integral_sub ((Real.fourierIntegral_convergent_iff w).mpr hf)
    ((Real.fourierIntegral_convergent_iff w).mpr hg)]

theorem wave_transform {k δ : ℝ} (hk : 0 < k) (hs : k ^ 2 + (π * δ) ^ 2 = π ^ 2)
    (w : V) :
    𝓕 (wave k δ : V → ℂ) w =
      (factor (Module.finrank ℝ V) (plus k δ) * gaussianAtom (minus k δ) w -
       factor (Module.finrank ℝ V) (minus k δ) * gaussianAtom (plus k δ) w) * (Complex.I / 2) := by
  have hp : 0 < (plus k δ).re := by simpa [plus] using hk
  have hm : 0 < (minus k δ).re := by simpa [minus] using hk
  have h : (wave k δ : V → ℂ) = _ := funext (wave_split (V := V) k δ)
  rw [h, fourier_diff_mul (gaussianAtom_integrable hp) (gaussianAtom_integrable hm),
    gaussianAtom_transform hp (plus_times_minus hs),
    gaussianAtom_transform hm ((mul_comm _ _).trans (plus_times_minus hs))]

end Sharpness

#print axioms Sharpness.wave_transform
#print axioms Sharpness.norm_factor
