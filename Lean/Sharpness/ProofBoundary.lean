import Sharpness.CESelection
import Sharpness.LargeProof
import Sharpness.LargeGammaRadial

/-! Unconditional restrictions on finite patches, followed by a separate
conditional reduction. See EightAndTwentyFour for the classification. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ}

/-- A strict LP obstruction. There is no packing or lattice premise. -/
theorem strict_large (hd : 1000 ≤ d) (he : Even d) :
    1 < LP d (radius d) := by
  obtain ⟨R,hR,hR2,hM⟩ := large_input_of_even hd he
  exact exclusion d (by simp [Space]) hd (radius_pos d) hR (radius_sq d).le hR2 hM
    (Ratios_nonempty _ (radius_pos d))

theorem patch_range (hd : 0 < d) (hp : Patches d (unitRadius d)) :
    8 ∣ d ∧ d < 1000 ∧ ∃ n : ℕ, 0 < n ∧ n ≤ d/24+1 ∧ unitRadius d ^ 2 = 2*n := by
  have h8 := (patches_force hd hp).1
  refine ⟨h8,?_,patch_index hd hp⟩
  by_contra! hbig
  obtain ⟨R,hR,hR2,hM⟩ := large_input h8 hbig
  have hm := dense_grid_minimum d hd ((patches_iff_grid hd).mp hp) (minimum_bound d hd)
  have hlt : 1 < LP d (unitRadius d) :=
    exclusion d (by simp [Space]) hbig (unitRadius_pos d) hR hm hR2 hM
      (Ratios_nonempty _ (unitRadius_pos d))
  rw [lp_unit d hd] at hlt
  exact lt_irrefl _ hlt

def GridSelection (d : ℕ) : Prop :=
  (∃ S : Set (Space d), Special (unitRadius d) S) →
    ∃ S : Set (Space d), Special (unitRadius d) S ∧ SquaredGrid 2 S

def ApproachingTests (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : 𝓢(Space d, ℂ), Feasible f (radius d) ∧ cost f < 1+ε

theorem classification_remaining (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (low : LowInputs d 2)
    (grid : 5 ≤ d → d ≠ 8 → d ≠ 24 → GridSelection d)
    (modular : 8 ∣ d → d < 1000 → d ≠ 8 → d ≠ 24 → ModularInput d (Space d))
    (tests : d = 8 ∨ d = 24 → ApproachingTests d) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) := by
  have hp : 0 < d := by omega
  by_cases h : d = 8 ∨ d = 24
  · exact ⟨cohn_elkies d hp r hr,fun _ => h,fun _ =>
      equality_scale d _ r (radius_pos d) hr (examples_of_tests h (tests h))⟩
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  refine classification_with_minimum d hd r hr low ?_
    (fun h8 hs => modular h8 hs h₁ h₂) large_input (fun he => (h he).elim)
  intro h5 he
  exact (patches_iff_special_grid hp).mpr (grid h5 h₁ h₂
    (special_packing hp (unitRadius_pos d) (lp_unit d hp) he))

theorem upper_mellin_witness : 1 < LP 1000 (radius 1000) :=
  strict_large le_rfl (by decide)

#print axioms strict_large
#print axioms patch_range
#print axioms classification_remaining
#print axioms upper_mellin_witness
end Sharpness.Packing
