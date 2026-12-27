import Sharpness.CEQuiet
import Boundaries

/-! Frontier of the dimension classification. All external mathematical
inputs are theorem parameters. The geometric condition concerns only
short disjoint pairs on the special covering packing, for each fixed
distance bound and each fixed tolerance. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter
namespace Sharpness.Packing
open HalfMass MagicBridge

def SparsePairs {d : ℕ} (S : Set (Space d)) : Prop :=
  ∀ B ε : ℝ, 0 < B → 0 < ε → ∀ T : ℝ, ∃ R : ℝ, ∃ s : Finset (Space d),
    T < R ∧ (s : Set (Space d)) ⊆ S ∧ (∀ x ∈ s, x ∈ ball 0 R) ∧
      15/16 * vol d R < s.card ∧ ¬ LargeMatching B ε s

theorem sparse_patches {d : ℕ} {r : ℝ} {S : Set (Space d)}
    (hr : 0 < r) (hs : Separated r S) (h : SparsePairs S) : Patches d r := by
  by_contra hn
  obtain ⟨B,ε,hB,hε,hu⟩ := uniform_obstruction hr hn
  obtain ⟨T,hT⟩ := eventually_atTop.1 hu
  obtain ⟨R,s,hR,hsub,hb,hc,hm⟩ := h B ε hB hε T
  exact hm (hT R hR.le s hb (fun _ hx _ hy hne => hs (hsub hx) (hsub hy) hne) hc)

theorem equality_patches {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r))
    (geom : ∀ (S : Set (Space d)) (f : Space d → ℂ), EqualityData (unitRadius d) S f →
      ApproxOptimizer (unitRadius d) f → QuietWindows (unitRadius d) S f → SparsePairs S) :
    Patches d (unitRadius d) := by
  obtain ⟨S,f,h,ha,hq⟩ := (equality_iff_windows hd hr).mp he
  exact sparse_patches (unitRadius_pos d) h.packing.sep (geom S f h ha hq)

theorem classification_frontier (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (h₃ : d = 3 → Li.Target 3 53 89 (18398089 / 10^8))
    (h₄ : d = 4 → Li.Target 4 30 66 (12914461 / 10^8))
    (u₃ : d = 3 → LowRanks.ballVolume 3 * (density 3 2).toReal ≤ 770271 / 10^6)
    (u₄ : d = 4 → LowRanks.ballVolume 4 * (density 4 2).toReal ≤ 636108 / 10^6)
    (geom : 5 ≤ d → d ≠ 8 → d ≠ 24 →
      ∀ (S : Set (Space d)) (f : Space d → ℂ), EqualityData (unitRadius d) S f →
        ApproxOptimizer (unitRadius d) f → QuietWindows (unitRadius d) S f → SparsePairs S)
    (finite : 8 ∣ d → 40 ≤ d → d ≤ 992 → Nonempty (Asym.ThetaCertificate d))
    (h₈ : RawTest 8 (Real.sqrt 2)) (h₂₄ : RawTest 24 2) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) := by
  apply Asym.classification_from_40 d hd r hr (Li.low_inputs d h₃ h₄ u₃ u₄)
    _ finite (tests_of_raw h₈ h₂₄)
  intro h5 h8 h24 he
  have hd' : 0 < d := by omega
  exact (patches_iff_energy hd').mp (equality_patches (by omega) hr
    ((sharp_iff_unit d hd' r hr).mpr he) (geom h5 h8 h24))

#print axioms sparse_patches
#print axioms equality_patches
#print axioms classification_frontier
end Sharpness.Packing
