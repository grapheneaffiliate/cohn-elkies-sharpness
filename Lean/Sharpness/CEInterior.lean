import Sharpness.CEJointContacts
import Sharpness.CEShellTrim
import Sharpness.CEObligations

/-! If the even-lattice conclusion fails, the same two fixed thresholds
detect a positive proportion of disjoint exceptional pairs in arbitrarily
deep interiors of dense samples with both contact and Fourier control. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Metric Filter MeasureTheory
open scoped FourierTransform
namespace Sharpness.Packing
open HalfMass MagicBridge
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

def InteriorObstruction (r : ℝ) (f : Space d → ℂ) : Prop :=
  ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧
    ∀ K : Set (Space d), IsCompact K → K.Nonempty → (∀ w ∈ K, 0 < (𝓕 f w).re) →
    ∀ ε L : ℝ, 0 < ε → 0 < L → ∀ᶠ R : ℝ in atTop, ∃ s : Finset (Space d),
      ContactPatch r R (31/32) f s ∧ (1-ε)*vol d (R+1+r) < s.card ∧
      (∫ w in K, rawSpectral s (R+1+r) w) < ε*s.card ∧
      ∃ t : Finset (Space d), t ⊆ s ∧ (∀ x ∈ t, x ∈ ball 0 (R-L)) ∧
        15/16 * vol d R < t.card ∧ LargeMatching B γ t

theorem interior_obstruction (hr : 0 < r) (h : JointContacts r f) (hn : ¬ Patches d r) :
    InteriorObstruction r f := by
  obtain ⟨B,γ,hB,hγ,hbad⟩ := uniform_obstruction hr hn
  refine ⟨B,γ,hB,hγ,?_⟩
  intro K hK hne hk ε L hε hL
  filter_upwards [h K hK hne hk ε hε,trim_dense (d:=d) hr L hL,hbad] with R hR ht hm
  obtain ⟨s,hs,hc,hq⟩ := hR
  obtain ⟨t,hts,hb,hn⟩ := ht s hs.enclosed hs.sep hs.many
  refine ⟨s,hs,hc,hq,t,hts,hb,hn,hm t ?_ ?_ hn⟩
  · exact fun _ hx => ball_subset_ball (by linarith : R-L ≤ R) (hb _ hx)
  · exact fun _ hx _ hy => hs.sep (hts hx) (hts hy)

theorem equality_contacts_or_patches (hd : 2 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    Patches d (unitRadius d) ∨
      ∃ (S : Set (Space d)) (g : Space d → ℂ), EqualityData (unitRadius d) S g ∧
        DualApprox (unitRadius d) g ∧ QuietWindows (unitRadius d) S g ∧
        ContactFamily (unitRadius d) g ∧ InteriorObstruction (unitRadius d) g := by
  by_cases hp : Patches d (unitRadius d)
  · exact .inl hp
  obtain ⟨S,g,hs,ha,hq,hc⟩ := (equality_iff_contacts hd hr).mp he
  have hu := unitRadius_pos d
  exact .inr ⟨S,g,hs,ha,hq,hc,interior_obstruction hu
    (joint_contacts (by omega) hu hs.optimizer ha.approx hc) hp⟩

theorem classification_from_contacts (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (h₃ : d = 3 → Li.Target 3 53 89 (18398089 / 10^8))
    (h₄ : d = 4 → Li.Target 4 30 66 (12914461 / 10^8))
    (u₃ : d = 3 → LowRanks.ballVolume 3 * (density 3 2).toReal ≤ 770271 / 10^6)
    (u₄ : d = 4 → LowRanks.ballVolume 4 * (density 4 2).toReal ≤ 636108 / 10^6)
    (geom : 5 ≤ d → d ≠ 8 → d ≠ 24 →
      ∀ (S : Set (Space d)) (f : Space d → ℂ), EqualityData (unitRadius d) S f →
        DualApprox (unitRadius d) f → QuietWindows (unitRadius d) S f →
        ContactFamily (unitRadius d) f → ¬ InteriorObstruction (unitRadius d) f)
    (finite : 8 ∣ d → 40 ≤ d → d ≤ 992 → Nonempty (Asym.ThetaCertificate d))
    (h₈ : RawTest 8 (Real.sqrt 2)) (h₂₄ : RawTest 24 2) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) := by
  apply Asym.classification_from_40 d hd r hr (Li.low_inputs d h₃ h₄ u₃ u₄)
    _ finite (tests_of_raw h₈ h₂₄)
  intro h5 h8 h24 he
  have hd' : 0 < d := by omega
  apply (patches_iff_energy hd').mp
  rcases equality_contacts_or_patches (by omega) hr
      ((sharp_iff_unit d hd' r hr).mpr he) with hp | ⟨S,g,hg,ha,hq,hc,ho⟩
  · exact hp
  exact (geom h5 h8 h24 S g hg ha hq hc ho).elim

theorem eight_peak_witness :
    ∃ f : Space 8 → ℂ, IntegrableOptimizer (unitRadius 8) f ∧
      DualApprox (unitRadius 8) f ∧ (f 0).re = 1 ∧ ∀ x ≠ 0, (f x).re < 1 := by
  have hr := unitRadius_pos 8
  obtain ⟨g,hg,ha⟩ := dual_approx hr (lp_unit 8 (by decide))
  exact ⟨g,hg,ha,by rw [hg.origin]; rfl, fun _ hx => hg.strict_peak hr hx⟩

#print axioms interior_obstruction
#print axioms equality_contacts_or_patches
#print axioms classification_from_contacts
#print axioms eight_peak_witness
end Sharpness.Packing
