import Sharpness.CEPhase
import Sharpness.LiSixteenPatches

/-! Finite strict bounds can replace the untruncated modular identities.
The geometric implication uses one scalar sum per finite configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing
open HalfMass

theorem range_of_energy {d : ℕ} (hd : 0 < d)
    (hs : SmallEnergy d (unitRadius d)) (h₈ : d ≠ 8) (h₂₄ : d ≠ 24) :
    8 ∣ d ∧ 32 ≤ d ∧ d ≤ 992 ∧ LP d (radius d) ≤ 1 := by
  have hp := energy_patches (unitRadius_pos d) hs
  obtain ⟨hm,hsmall,n,_,hn,he⟩ := patch_range hd hp
  have h₁₆ : d ≠ 16 := by
    rintro rfl
    exact Li.no_patches_sixteen hp
  refine ⟨hm,by omega,by omega,?_⟩
  have hr : unitRadius d ≤ radius d := by
    have ht : (n:ℝ) ≤ (↑(d/24+1 : ℕ) : ℝ) := by exact_mod_cast hn
    nlinarith [radius_pos d,radius_sq d]
  have h := (cutoff_mono hr (Ratios_nonempty (Space d) (unitRadius_pos d))).2
  exact h.trans (lp_unit d hd).le

theorem energy_obstruction_sixteen :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in Filter.atTop,
      ∀ s : Finset (Space 16), (∀ x ∈ s, x ∈ Metric.ball 0 R) →
      Separated (unitRadius 16) (s : Set (Space 16)) →
      15/16 * vol 16 R < s.card → (s.card:ℝ) * c < gridEnergy s :=
  grid_energy_gap (unitRadius_pos 16) Li.no_patches_sixteen

theorem classification_via_energy (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (low : LowInputs d 2)
    (geom : 5 ≤ d → d ≠ 8 → d ≠ 24 → density d (unitRadius d) = 1 →
      SmallEnergy d (unitRadius d))
    (finite : 8 ∣ d → 32 ≤ d → d ≤ 992 → 1 < LP d (radius d))
    (tests : d = 8 ∨ d = 24 → ApproachingTests d) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) := by
  have hp : 0 < d := by omega
  refine ⟨cohn_elkies d hp r hr,?_,fun h =>
    equality_scale d _ r (radius_pos d) hr (examples_of_tests h (tests h))⟩
  intro h
  have he : (density d r).toReal = LP d r := by rw [h,ENNReal.toReal_ofReal (lp_pos d hr).le]
  have hlow := low_inputs_scaled d r hr low
  rcases (show d = 3 ∨ d = 4 ∨ 5 ≤ d by omega) with h3 | h4 | h5
  · obtain ⟨lb,ub⟩ := hlow.1 h3
    exact ((LowRanks.three _ _ lb ub).ne (by rw [he])).elim
  · obtain ⟨lb,ub⟩ := hlow.2 h4
    exact ((LowRanks.four _ _ lb ub).ne (by rw [he])).elim
  · by_contra! hx
    have hm := geom h5 hx.1 hx.2 ((sharp_iff_unit d hp r hr).mp h)
    obtain ⟨h8,h32,h992,hlo⟩ := range_of_energy hp hm hx.1 hx.2
    exact (finite h8 h32 h992).not_ge hlo

#print axioms range_of_energy
#print axioms energy_obstruction_sixteen
#print axioms classification_via_energy
end Sharpness.Packing
