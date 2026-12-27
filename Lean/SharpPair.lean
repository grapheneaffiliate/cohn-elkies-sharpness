import BroadClassification
import InsidePacking

/-!
# Equality for an individual packing and an individual Fourier test

The first equivalence starts with any admissible pair. The second result
constructs two very different maximizers attaining the same test bound.
The final classification compares existence of such a pair with equality
of the optima, in every dimension at least three and at every positive scale.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Metric MeasureTheory
open scoped FourierTransform ENNReal Pointwise
namespace Sharpness.Packing
open Extension Stability Rigidity
variable {d : ℕ} {r : ℝ} {S : Set (Space d)} {f : Space d → ℂ}

/-- The test may be nonradial and the set may be nonperiodic.
Any match forces both optima, the dimension and actual finite samples. -/
theorem sharp_pair_iff (hd : 3 ≤ d) (hr : 0 < r)
    (hs : Separated r S) (hf : Test r f) :
    upper S = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re) ↔
      (d = 8 ∨ d = 24) ∧ upper S = density d r ∧
      (f 0).re / (𝓕 f 0).re = LP d r ∧
      Inside (unitRadius d) ((unitRadius d/r) • S) := by
  obtain ⟨hle,hc⟩ := classification d hd r hr
  constructor
  · intro he
    have hus : upper S ≤ density d r := le_iSup₂_of_le S hs le_rfl
    have hlo := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hf.pos).mpr (hf.bound hr))
    have hu : upper S = ENNReal.ofReal (LP d r) :=
      (hus.trans hle).antisymm (hlo.trans he.ge)
    have hdens := hle.antisymm (hu.ge.trans hus)
    have hqle : (f 0).re / (𝓕 f 0).re ≤ LP d r :=
      (ENNReal.ofReal_le_ofReal_iff (lp_pos d hr).le).mp (he.ge.trans hu.le)
    exact ⟨hc.mp hdens,hu.trans hdens.symm,hqle.antisymm ((le_div_iff₀ hf.pos).mpr (hf.bound hr)),
      inside_maximizer hd hr hs hu⟩
  rintro ⟨hm,hu,hq,_⟩
  rw [hu,hq]
  exact hc.mpr hm

/-- At each sharp dimension and scale a periodic model and a nonperiodic
nonmodel both attain the same bound for one admissible function. -/
theorem two_packing_witnesses (hd : d = 8 ∨ d = 24) (hr : 0 < r) :
    ∃ (f : Space d → ℂ) (A B : Set (Space d)),
      Test r f ∧ (f 0).re / (𝓕 f 0).re = LP d r ∧
      Separated r A ∧ Shape r A ∧ PeriodLattice A ∧
      Separated r B ∧ ¬ Shape r B ∧ ¬ PeriodLattice B ∧
      upper A = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re) ∧ upper B = upper A := by
  obtain ⟨f,hf,hq⟩ := attained (d:=d) (by omega) hr
  obtain ⟨ha,hp,hu,_,_⟩ := model_witnesses d hd r hr
  obtain ⟨B,hb,hv,hn,ht,_⟩ := counterexample hd hr
  exact ⟨f,_,B,hf,hq,ha,Volume.scaled_model_shape d r,hp,hb,hn,ht,
    by rw [hq]; exact hu,hv.trans hu.symm⟩

theorem sharp_pair_exists (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    (∃ (S : Set (Space d)) (f : Space d → ℂ), Separated r S ∧ Test r f ∧
        upper S = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re)) ↔ d = 8 ∨ d = 24 := by
  constructor
  · rintro ⟨S,f,hs,hf,h⟩
    exact ((sharp_pair_iff hd hr hs hf).mp h).1
  intro h
  obtain ⟨f,A,_,hf,_,ha,_,_,_,_,_,hu,_⟩ := two_packing_witnesses h hr
  exact ⟨A,f,ha,hf,hu⟩

/-- Full classification of equality of values and equality at witnesses.
The minimum is for the continuous integrable tests. -/
theorem theorem_8_and_24 (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    IsLeast (quotients d r) (LP d r) ∧
    density d r ≤ ENNReal.ofReal (LP d r) ∧
    (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) ∧
    ((∃ (S : Set (Space d)) (f : Space d → ℂ), Separated r S ∧ Test r f ∧
        upper S = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re)) ↔ d = 8 ∨ d = 24) ∧
    ((∃ S : Set (Space d), Separated r S ∧
       Inside (unitRadius d) ((unitRadius d/r) • S)) ↔ d = 8 ∨ d = 24) := by
  obtain ⟨hle,he⟩ := classification d hd r hr
  exact ⟨(broad_classification d hd r hr).1,hle,he,sharp_pair_exists d hd r hr,
    (equality_iff_inside d hd r hr).symm.trans he⟩

#print axioms sharp_pair_iff
#print axioms two_packing_witnesses
#print axioms sharp_pair_exists
#print axioms theorem_8_and_24

end Sharpness.Packing
