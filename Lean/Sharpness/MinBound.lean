import Sharpness.MinModular
import Sharpness.MinExpansion
import Sharpness.MinTheta
import Sharpness.CEFinal

/-! The minimum bound, for every positive dimension. -/
set_option autoImplicit false
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Sharpness.Packing
open HalfMass

theorem minimum_bound (d : ℕ) (hd : 0 < d) : MinimumBound d := by
  intro L _ _ he hv
  have hi : IntegralHull L := by
    intro x hx y hy
    obtain ⟨a,ha⟩ := he x hx
    obtain ⟨b,hb⟩ := he y hy
    obtain ⟨c,hc⟩ := he (x-y) (L.sub_mem hx hy)
    rw [norm_sub_sq_real] at hc
    refine ⟨(a:ℤ)+b-c,?_⟩
    push_cast
    linarith
  have hP := gaussian_poisson L hi hv
  have ht := ThetaPhase.eight_dvd_of_poisson ((↑) : L → Space d) (fun x => he _ x.property) hP
  have h8 : 8 ∣ d := by simpa [Space] using ht
  obtain ⟨m,hm⟩ := h8
  obtain ⟨F,hF⟩ := min_theta_modular L hm he hP
  by_contra! hn
  apply Minimum.no_modular_gap (m:=m) (by omega) F (theta_coeff_zero L he F hF)
  intro n hn' hu
  exact theta_coeff_gap L he F hF (s:=d/24+1) hn hn' (by omega)

theorem classification_with_minimum (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (low : LowInputs d 2)
    (patches : 5 ≤ d → density d (unitRadius d) = 1 → Patches d (unitRadius d))
    (modular : 8 ∣ d → d < 1000 → ModularInput d (Space d))
    (mellin : 8 ∣ d → 1000 ≤ d → LargeInput d)
    (examples : d = 8 ∨ d = 24 → ∃ u : ℝ, 0 < u ∧ Matched d u) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) := by
  exact classification_via_patches d hd r hr low patches
    (fun _ => minimum_bound d (by omega)) modular mellin examples

#print axioms minimum_bound
#print axioms classification_with_minimum
end Sharpness.Packing
