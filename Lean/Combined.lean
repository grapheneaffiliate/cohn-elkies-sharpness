import Proposed
import SosExact
import Sharpness.GridDimensions

/-! The dimension classification for normalized even-distance grids, together
with the two sharp examples for the unrestricted density problem. -/
set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
open MagicBridge
variable {d : ℕ}

theorem radius_unit (h : d = 8 ∨ d = 24) : radius d = unitRadius d :=
  (unique_unit d (by omega) _ (radius_pos d)).mp (MagicBridge.units h).1

theorem normalized_example (h : d = 8 ∨ d = 24) : EvenCertificate d (unitRadius d) := by
  rw [← radius_unit h]
  obtain ⟨L,h₁,h₂,hi,hv,he,hs,_⟩ := example_witness h
  exact ⟨L,h₁,h₂,hi,hv,he,hs⟩

theorem even_certificate_iff_dimensions (hd : 0 < d) :
    EvenCertificate d (unitRadius d) ↔ d = 8 ∨ d = 24 :=
  ⟨even_certificate_dimensions hd,normalized_example⟩

theorem patches_iff_dimensions (hd : 0 < d) :
    Patches d (unitRadius d) ↔ d = 8 ∨ d = 24 :=
  (patches_iff_lattice hd).trans (even_certificate_iff_dimensions hd)

theorem grid_iff_dimensions (hd : 0 < d) :
    DenseGrid d ↔ d = 8 ∨ d = 24 :=
  (patches_iff_grid hd).symm.trans (patches_iff_dimensions hd)

theorem energy_iff_dimensions (hd : 0 < d) :
    SmallEnergy d (unitRadius d) ↔ d = 8 ∨ d = 24 :=
  (patches_iff_energy hd).symm.trans (patches_iff_dimensions hd)

theorem sharp_in_eight (r : ℝ) (hr : 0 < r) :
    density 8 r = ENNReal.ofReal (LP 8 r) := MagicBridge.sharp (Or.inl rfl) r hr

theorem sharp_in_twenty_four (r : ℝ) (hr : 0 < r) :
    density 24 r = ENNReal.ofReal (LP 24 r) := MagicBridge.sharp (Or.inr rfl) r hr

theorem general_bound_and_examples (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (d = 8 ∨ d = 24 → density d r = ENNReal.ofReal (LP d r)) :=
  ⟨cohn_elkies d hd r hr,fun h => MagicBridge.sharp h r hr⟩

theorem unclassified_case (hd : 2 ≤ d) (r : ℝ) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24 ∨
      (d ≠ 8 ∧ d ≠ 24 ∧
      ∃ (S : Set (Space d)) (f : Space d → ℂ), EqualityData (unitRadius d) S f ∧
      DualApprox (unitRadius d) f ∧ QuietWindows (unitRadius d) S f ∧
      ContactFamily (unitRadius d) f ∧ InteriorObstruction (unitRadius d) f) := by
  constructor
  · intro h
    by_cases h8 : d = 8
    · exact Or.inl h8
    right
    by_cases h24 : d = 24
    · exact Or.inl h24
    exact Or.inr ⟨h8,h24,equality_forces_obstruction hd h8 h24 hr h⟩
  · rintro (h|h|⟨_,_,S,f,h,_,_,_,_⟩)
    · exact MagicBridge.sharp (Or.inl h) r hr
    · exact MagicBridge.sharp (Or.inr h) r hr
    · exact (sharp_iff_special (by omega) hr).mpr ⟨S,h.packing.sep,h.packing.dense,h.packing.persist⟩

theorem sharp_case_above_four (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24 ∨
      (5 ≤ d ∧ d ≠ 8 ∧ d ≠ 24 ∧
      ∃ (S : Set (Space d)) (f : Space d → ℂ), EqualityData (unitRadius d) S f ∧
      DualApprox (unitRadius d) f ∧ QuietWindows (unitRadius d) S f ∧
      ContactFamily (unitRadius d) f ∧ InteriorObstruction (unitRadius d) f) := by
  have h := unclassified_case (d:=d) (by omega) r hr
  constructor
  · intro he
    rcases h.mp he with h8|h24|hb
    · exact Or.inl h8
    · exact Or.inr (Or.inl h24)
    · exact Or.inr (Or.inr ⟨five_le_of_sharp hd hr he,hb⟩)
  · rintro (h8|h24|⟨_,hb⟩)
    · exact h.mpr (Or.inl h8)
    · exact h.mpr (Or.inr (Or.inl h24))
    · exact h.mpr (Or.inr (Or.inr hb))

theorem classification_iff_geometry :
    (∀ d : ℕ, 3 ≤ d → ∀ r : ℝ, 0 < r →
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24)) ↔
    (∀ d : ℕ, 5 ≤ d → density d (unitRadius d) = ENNReal.ofReal (LP d (unitRadius d)) →
      Patches d (unitRadius d)) := by
  constructor
  · intro h d hd he
    exact (patches_iff_dimensions (by omega)).mpr ((h d (by omega) _ (unitRadius_pos d)).mp he)
  · intro h d hd r hr
    constructor
    · intro he
      have hn := equality_scale d r (unitRadius d) hr (unitRadius_pos d) he
      exact patch_dimensions (by omega) (h d (five_le_of_sharp hd hr he) hn)
    · intro he
      exact MagicBridge.sharp he r hr

#print axioms sharp_case_above_four
#print axioms classification_iff_geometry
#print axioms radius_unit
#print axioms normalized_example
#print axioms even_certificate_iff_dimensions
#print axioms patches_iff_dimensions
#print axioms grid_iff_dimensions
#print axioms energy_iff_dimensions
#print axioms sharp_in_eight
#print axioms sharp_in_twenty_four
#print axioms general_bound_and_examples
#print axioms unclassified_case
end Sharpness.Packing
