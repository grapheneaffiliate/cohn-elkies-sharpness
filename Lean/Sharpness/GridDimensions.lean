import Sharpness.Theta48
import Sharpness.Theta72
import Sharpness.Theta32
import Sharpness.MirrorTheorem
import Sharpness.CEInterior

/-! Closing the entire finite range and classifying normalized grid certificates. -/
set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ}

theorem finite_strict (h8 : 8 ∣ d) (hl : 32 ≤ d) (hu : d ≤ 992) :
    1 < LP d (radius d) := by
  by_cases h32 : d = 32
  · subst d
    exact Asym.D32.strict
  by_cases h48 : d = 48
  · subst d
    exact Asym.D48.strict
  by_cases h72 : d = 72
  · subst d
    exact Asym.D72.strict
  exact Mellin.Mirror.strict_at_cutoff h8 (by omega) hu h48 h72

theorem energy_dimensions (hd : 0 < d) (hs : SmallEnergy d (unitRadius d)) :
    d = 8 ∨ d = 24 := by
  by_contra! hx
  obtain ⟨h8,hl,hu,he⟩ := range_of_energy hd hs hx.1 hx.2
  exact (finite_strict h8 hl hu).not_ge he

theorem patch_dimensions (hd : 0 < d) (hs : Patches d (unitRadius d)) :
    d = 8 ∨ d = 24 :=
  energy_dimensions hd ((patches_iff_energy hd).mp hs)

theorem grid_dimensions (hd : 0 < d) (hs : DenseGrid d) : d = 8 ∨ d = 24 :=
  patch_dimensions hd ((patches_iff_grid hd).mpr hs)

theorem even_certificate_dimensions (hd : 0 < d) (hs : EvenCertificate d (unitRadius d)) :
    d = 8 ∨ d = 24 :=
  patch_dimensions hd ((patches_iff_lattice hd).mpr hs)

theorem grid_energy_separation (hd : 0 < d) (h8 : d ≠ 8) (h24 : d ≠ 24) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in Filter.atTop,
      ∀ s : Finset (Space d), (∀ x ∈ s, x ∈ Metric.ball 0 R) →
      Separated (unitRadius d) (s : Set (Space d)) →
      15/16 * vol d R < s.card → (s.card:ℝ) * c < gridEnergy s :=
  grid_energy_gap (unitRadius_pos d) fun hs => (patch_dimensions hd hs).elim h8 h24

theorem equality_forces_obstruction (hd : 2 ≤ d) (h8 : d ≠ 8) (h24 : d ≠ 24)
    {r : ℝ} (hr : 0 < r) (he : density d r = ENNReal.ofReal (LP d r)) :
    ∃ (S : Set (Space d)) (f : Space d → ℂ), EqualityData (unitRadius d) S f ∧
      DualApprox (unitRadius d) f ∧ QuietWindows (unitRadius d) S f ∧
      ContactFamily (unitRadius d) f ∧ InteriorObstruction (unitRadius d) f := by
  rcases equality_contacts_or_patches hd hr he with hp | h
  · exact ((patch_dimensions (by omega) hp).elim h8 h24).elim
  exact h

#print axioms finite_strict
#print axioms energy_dimensions
#print axioms patch_dimensions
#print axioms grid_dimensions
#print axioms even_certificate_dimensions
#print axioms grid_energy_separation
#print axioms equality_forces_obstruction
end Sharpness.Packing
