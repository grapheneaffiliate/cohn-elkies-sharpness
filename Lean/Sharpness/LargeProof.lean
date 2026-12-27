import Sharpness.LargeLower
import Sharpness.LargeUpper
import Sharpness.LargeGamma
import Sharpness.LargeProfile

/-!
# Strict half-mass estimate in every even dimension from 1000 onward

The proof takes the anti-Fourier eigenfunction directly. Pairing with
Gaussians gives the Mellin identity, the reflected polynomial gives a
center-line estimate, and Mellin inversion controls the radial mass.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped FourierTransform SchwartzMap Real
noncomputable section
namespace Sharpness.Mellin
open Packing

theorem profile_strict {k : ℕ} (hk : 500 ≤ k) (f : ℝ → ℂ) (hf : Continuous f)
    (hc : ∀ s : ℂ, 0 ≤ s.re → MellinConvergent f s)
    (hd : ∀ s : ℂ, 0 ≤ s.re → DifferentiableAt ℂ (mellin f) s)
    (hb : ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2*k → ‖mellin f s‖ ≤ C)
    (hΦ : ∀ t : ℝ, 0 < t → phi k f t = -((t:ℂ)^k)⁻¹ * phi k f (1/t))
    (hN : 0 < ∫ r in Ioi (0:ℝ), r^(2*k-1:ℕ)*‖f r‖)
    {R : ℝ} (hR : 0 < R) (hR' : R^2 = 9*(2*k:ℝ)/100) :
    (∫ r in Ioo (0:ℝ) R, r^(2*k-1:ℕ)*‖f r‖) <
      (∫ r in Ioi (0:ℝ), r^(2*k-1:ℕ)*‖f r‖)/2 := by
  have hk' : 0 < k := by omega
  have hm : Continuous (fun y : ℝ => mellin f (↑(k:ℝ) + y * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hd _ (show 0 ≤ (↑(k:ℝ) + y * Complex.I).re by simp)).continuousAt.comp
      (f := fun y : ℝ => ↑(k:ℝ) + y * Complex.I) (by fun_prop)
  obtain ⟨hD,hB,h1⟩ := scaled_upper hk' hR hc hd hb hN
  have h0 := scaled_lower hk' hR hR' hN hd
    (fun _ hz hu => gamma_reflect hk' f (fun s hs => hc s hs.le) hΦ hz hu) h1
  exact mass_of_strip hk hR hN hf (hc _ (by simp)) hm hD hB h0 h1

theorem strict_even {k : ℕ} (hk : 500 ≤ k) {R : ℝ} (hR : 0 < R)
    (hR' : R^2 = 9*(2*k:ℝ)/100) : HalfMass.Strict (Space (2*k)) R := by
  intro g hr _ hne hg hz
  have hk' : 0 < k := by omega
  let e := EuclideanSpace.basisFun (Fin (2*k)) ℝ ⟨0,by omega⟩
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨C,hC,hfull,hball⟩ := polar_norm hk' g e he hr
  have hnorm : 0 < ∫ x, ‖g x‖ := by
    obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hne
    exact integral_pos_of_integrable_nonneg_ne_zero (x := x) g.continuous.norm
      g.integrable.norm (fun x => norm_nonneg _) (norm_ne_zero_iff.mpr hx)
  rw [hfull] at hnorm
  have hN := pos_of_mul_pos_right hnorm hC.le
  have h := profile_strict hk _ (profile_continuous g e)
    (fun _ hs => profile_convergent hk' he hz hs)
    (fun _ hs => profile_differentiable hk' he hz hs)
    (profile_bounded hk' he hz) (fun _ ht => phi_identity hk' g e he hr hg ht)
    hN hR hR'
  rw [hball,hfull,mul_div_assoc]
  exact mul_lt_mul_of_pos_left h hC

#print axioms profile_strict
#print axioms strict_even
end Sharpness.Mellin

namespace Sharpness.Packing

theorem large_input_of_even {d : ℕ} (hd : 1000 ≤ d) (he : Even d) : LargeInput d := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, d = 2*k := even_iff_two_dvd.mp he
  subst d
  have hk' : 500 ≤ k := by omega
  have hp : 0 < 9*(2*k:ℝ)/100 := by
    have : 0 < k := by omega
    positivity
  have hs := Real.sq_sqrt hp.le
  exact ⟨_,Real.sqrt_pos.mpr hp,by push_cast; exact hs,Mellin.strict_even hk' (by positivity) hs⟩

theorem large_input {d : ℕ} (h8 : 8 ∣ d) (hd : 1000 ≤ d) : LargeInput d :=
  large_input_of_even hd (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 8) h8))

#print axioms large_input_of_even
#print axioms large_input
end Sharpness.Packing
