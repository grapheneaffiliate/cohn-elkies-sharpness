import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
The theorem arguments below match the upstream declarations in
math-inc/Sphere-Packing-Lean at 1e98fb493088948ca7bbf47d7faed49cc5b39fc4.
They are ordinary binders. No external proof is assumed in the environment.
-/
set_option autoImplicit false
open scoped SchwartzMap FourierTransform
namespace Sharpness.Packing.MagicBridge
local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)
local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)
local notation "FT" => FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ)

/-- Interface to a sharp Schwartz function, independent of both implementation projects. -/
def RawTest (d : ℕ) (r : ℝ) : Prop :=
  ∃ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (P : ℝ → ℂ),
    (∀ x, f x = P (‖x‖ ^ 2)) ∧
    (∀ x, ((f x).re : ℂ) = f x) ∧
    (∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x) ∧
    f 0 = 1 ∧ 𝓕 f 0 = 1 ∧
    (∀ x, ‖x‖ ≥ r → (f x).re ≤ 0) ∧
    (∀ x, (𝓕 f x).re ≥ 0)

theorem from_g (g : 𝓢(ℝ⁸, ℂ)) (gRadial : 𝓢(ℝ, ℂ))
    (g_apply_eq_gRadial_norm_sq : ∀ (x : ℝ⁸), g x = gRadial (‖x‖ ^ 2))
    (g_real : ∀ x : ℝ⁸, (↑(g x).re : ℂ) = g x)
    (g_real_fourier : ∀ x : ℝ⁸, (↑((𝓕 g x).re : ℂ)) = (𝓕 g x))
    (g_zero : g 0 = 1)
    (fourier_g_zero : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) g 0 = 1)
    (g_cohnElkies₁ : ∀ x : ℝ⁸, ‖x‖ ≥ Real.sqrt 2 → (g x).re ≤ 0)
    (g_cohnElkies₂ : ∀ x : ℝ⁸, (𝓕 g x).re ≥ 0) :
    RawTest 8 (Real.sqrt 2) :=
  ⟨g, gRadial, g_apply_eq_gRadial_norm_sq, g_real, g_real_fourier,
    g_zero, fourier_g_zero, g_cohnElkies₁, g_cohnElkies₂⟩

theorem from_f (f : 𝓢(ℝ²⁴, ℂ)) (aProfile bProfile : ℝ → ℂ)
    (f_apply : ∀ (x : ℝ²⁴), f x =
      (- (Real.pi * Complex.I) / (113218560 : ℂ)) * aProfile (‖x‖ ^ (2 : ℕ)) -
        (Complex.I / ((262080 : ℂ) * Real.pi)) * bProfile (‖x‖ ^ (2 : ℕ)))
    (f_real : ∀ x : ℝ²⁴, (↑(f x).re : ℂ) = f x)
    (f_real_fourier : ∀ x : ℝ²⁴, (↑((FT f x).re : ℂ)) = FT f x)
    (f_zero : f 0 = 1)
    (fourier_f_zero : (FT f) 0 = 1)
    (f_cohnElkies₁ : ∀ x : ℝ²⁴, ‖x‖ ≥ 2 → (f x).re ≤ 0)
    (f_cohnElkies₂ : ∀ y : ℝ²⁴, (FT f y).re ≥ 0) :
    RawTest 24 2 :=
  ⟨f, fun u => (- (Real.pi * Complex.I) / (113218560 : ℂ)) * aProfile u -
        (Complex.I / ((262080 : ℂ) * Real.pi)) * bProfile u,
    f_apply, f_real, f_real_fourier, f_zero, fourier_f_zero, f_cohnElkies₁, f_cohnElkies₂⟩

#print axioms from_g
#print axioms from_f
end Sharpness.Packing.MagicBridge
