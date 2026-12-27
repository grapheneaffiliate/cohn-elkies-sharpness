import Sharpness.FourRows
import Sharpness.ThetaPhase

/-!
# The simultaneous dimension tests

The phase is tested on a two-step orbit, and the other rows use the
value and E₂-partial coefficients of actual monomials. No packing
interpretation is built into either predicate.
-/

set_option autoImplicit false
namespace Sharpness
open ThetaPhase JetRank

def CoefficientTest (d : ℕ) : Prop :=
  ∃ P H : JetRank.Vector, H 0 = 1 ∧
    ∀ a b c : ℕ, a ≤ 2 → 2*a+4*b+6*c=d/2+2 →
      jetTest (d/24+1) P H a b c = 0

theorem why_8_24 (d : ℕ) (hd : 0 < d) :
    ((∃ u v, Orbit d u v) ∧ CoefficientTest d) ↔ d = 8 ∨ d = 24 := by
  rw [orbit_iff]
  by_cases hm : 8 ∣ d
  · have h := unshifted_iff (d/2) (by omega) (by omega)
    simp only [jetTest_eq, show d/2/12=d/24 by omega] at h
    unfold CoefficientTest
    rw [h]
    omega
  · omega

theorem four_rows_iff (d : ℕ) (hd : 0 < d) :
    ((∃ u v, Orbit d u v) ∧ Compatible d) ↔ d = 8 ∨ d = 24 := by
  rw [orbit_iff]
  by_cases hm : 8 ∣ d
  · rw [compatible_iff d hd hm, and_iff_right hm]
  · omega

theorem sharp_orbits :
    (Orbit 8 1 (-4) ∧ Compatible 8) ∧
    (Orbit 24 1 (-64) ∧ Compatible 24) :=
  ⟨⟨orbit_eight, compatible8⟩, ⟨orbit_twenty_four, compatible24⟩⟩

theorem phase_alone_insufficient :
    (∃ u v, Orbit 16 u v) ∧ ¬ Compatible 16 :=
  ⟨(orbit_iff 16).mpr (by decide), incompatible16⟩

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ι : Type*} [Nonempty ι]

theorem dimension_of_poisson_and_tests (X : ι → V)
    (heven : ∀ i, ∃ m : ℕ, ‖X i‖ ^ 2 = 2 * m)
    (hP : GaussianPoisson X) (hd : 0 < Module.finrank ℝ V)
    (h : CoefficientTest (Module.finrank ℝ V)) :
    Module.finrank ℝ V = 8 ∨ Module.finrank ℝ V = 24 :=
  (why_8_24 _ hd).mp ⟨(orbit_iff _).mpr (eight_dvd_of_poisson X heven hP), h⟩

theorem dimension_of_poisson_and_rows (X : ι → V)
    (heven : ∀ i, ∃ m : ℕ, ‖X i‖ ^ 2 = 2 * m)
    (hP : GaussianPoisson X) (hd : 0 < Module.finrank ℝ V)
    (h : Compatible (Module.finrank ℝ V)) :
    Module.finrank ℝ V = 8 ∨ Module.finrank ℝ V = 24 :=
  (compatible_iff _ hd (eight_dvd_of_poisson X heven hP)).mp h

end

#print axioms why_8_24
#print axioms four_rows_iff
#print axioms sharp_orbits
#print axioms phase_alone_insufficient
#print axioms dimension_of_poisson_and_tests
#print axioms dimension_of_poisson_and_rows

end Sharpness
