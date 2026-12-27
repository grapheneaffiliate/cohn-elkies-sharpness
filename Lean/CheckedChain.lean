import Adapter
set_option autoImplicit false
open scoped SchwartzMap FourierTransform
namespace Sharpness.Packing.MagicBridge
local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)
local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)

theorem checked_chain (g : 𝓢(ℝ⁸, ℂ)) (gRadial : 𝓢(ℝ, ℂ))
    (g_apply_eq_gRadial_norm_sq : ∀ (x : ℝ⁸), g x = gRadial (‖x‖ ^ 2))
    (g_real : ∀ x : ℝ⁸, (↑(g x).re : ℂ) = g x)
    (g_real_fourier : ∀ x : ℝ⁸, (↑((𝓕 g x).re : ℂ)) = (𝓕 g x))
    (g_zero : g 0 = 1)
    (fourier_g_zero : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g 0 = 1)
    (g_cohnElkies₁ : ∀ x : ℝ⁸, ‖x‖ ≥ Real.sqrt 2 → (g x).re ≤ 0)
    (g_cohnElkies₂ : ∀ x : ℝ⁸, (𝓕 g x).re ≥ 0)
    (f : 𝓢(ℝ²⁴, ℂ)) (aProfile bProfile : ℝ → ℂ)
    (f_apply : ∀ (x : ℝ²⁴), f x =
      (- (Real.pi * Complex.I) / (113218560 : ℂ)) * aProfile (‖x‖ ^ (2 : ℕ)) -
        (Complex.I / ((262080 : ℂ) * Real.pi)) * bProfile (‖x‖ ^ (2 : ℕ)))
    (f_real : ∀ x : ℝ²⁴, (↑(f x).re : ℂ) = f x)
    (f_real_fourier : ∀ x : ℝ²⁴, (↑((FT f x).re : ℂ)) = FT f x)
    (f_zero : f 0 = 1)
    (fourier_f_zero : (FT f) 0 = 1)
    (f_cohnElkies₁ : ∀ x : ℝ²⁴, ‖x‖ ≥ 2 → (f x).re ≤ 0)
    (f_cohnElkies₂ : ∀ y : ℝ²⁴, (FT f y).re ≥ 0)
    {d : ℕ} (hd : d = 8 ∨ d = 24) (r : ℝ) (hr : 0 < r) :
    ApproachingTests d ∧
    (LP d (radius d) = 1 ∧ density d (radius d) = 1) ∧
    density d r = ENNReal.ofReal (LP d r) := by
  have raw_eight := from_g g gRadial g_apply_eq_gRadial_norm_sq g_real g_real_fourier g_zero fourier_g_zero g_cohnElkies₁ g_cohnElkies₂
  have raw_twenty_four := from_f f aProfile bProfile f_apply f_real f_real_fourier f_zero fourier_f_zero f_cohnElkies₁ f_cohnElkies₂
  have tests := tests_of_raw raw_eight raw_twenty_four hd
  exact ⟨tests, examples_unit_of_tests hd tests, sharp_of_raw raw_eight raw_twenty_four hd r hr⟩

#print axioms checked_chain
end Sharpness.Packing.MagicBridge
