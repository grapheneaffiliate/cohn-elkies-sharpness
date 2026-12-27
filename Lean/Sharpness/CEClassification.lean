import Sharpness.CEGridEight
import Sharpness.CEZeros

/-! Reduction for the density extrema. The hypotheses of this reduction are explicit. -/
set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
open MeasureTheory HalfMass

def DenseGrid (d : ℕ) : Prop :=
  ∃ S : Set (Space d), Separated (unitRadius d) S ∧
    ENNReal.ofReal (1 / Real.sqrt 2) < upper S ∧ SquaredGrid 2 S

theorem dense_grid_eight (d : ℕ) (hd : 0 < d) (h : DenseGrid d) : 8 ∣ d := by
  obtain ⟨S,hs,he,hg⟩ := h
  exact grid_eight hd (unitRadius_pos d) hs he (lp_unit d hd) hg

/-- The extremal-minimum estimate in MinBound only concerns even integral
lattices of covolume one. -/
def MinimumBound (d : ℕ) : Prop :=
  ∀ L : Submodule ℤ (Space d), ∀ [DiscreteTopology L] [IsZLattice ℝ L],
    (∀ x ∈ L, ∃ m : ℕ, ‖x‖^2 = 2*m) → ZLattice.covolume L volume = 1 →
    ∃ x ∈ L, x ≠ 0 ∧ ‖x‖^2 ≤ 2*((d/24+1 : ℕ) : ℝ)

theorem dense_grid_minimum (d : ℕ) (hd : 0 < d) (h : DenseGrid d) (hm : MinimumBound d) :
    unitRadius d ^ 2 ≤ 2*((d/24+1 : ℕ) : ℝ) := by
  obtain ⟨S,hs,he,hg⟩ := h
  obtain ⟨_,_,_,hv,_,hmin⟩ :=
    grid_structure hd (unitRadius_pos d) hs he (lp_unit d hd) hg
  obtain ⟨x,hx,hne,hx'⟩ := hm (hullZ S) (fun _ hi => hullZ_even hg hi) hv
  exact (pow_le_pow_left₀ (unitRadius_pos d).le (hmin _ hx hne) 2).trans hx'

def Extraction (d : ℕ) : Prop :=
  ∀ S : Set (Space d), Separated (unitRadius d) S → upper S = 1 →
    Joint (unitRadius d) S → Tight d (unitRadius d) →
    Submodule.span ℝ (shortDifferences (unitRadius d) S) = ⊤ → DenseGrid d

theorem grid_of_extraction (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r)
    (h : density d r = ENNReal.ofReal (LP d r)) (hex : Extraction d) : DenseGrid d := by
  obtain ⟨S,hs,he⟩ := (unit_packing_iff d hd r hr).mp h
  have hu := unitRadius_pos d
  have hh : upper S = ENNReal.ofReal (LP d (unitRadius d)) := by
    rw [he,lp_unit d hd,ENNReal.ofReal_one]
  exact hex S hs he (joint_of_upper hd hu hs hh)
    (equality_tight hd hu (equality_scale d r _ hr hu h))
    (short_span hd hu hs (by rw [hh, ENNReal.ofReal_lt_ofReal_iff (lp_pos d hu)]
                             exact half_lt_self (lp_pos d hu)))

theorem classification_reduced (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (low : LowInputs d 2)
    (extract : 5 ≤ d → Extraction d)
    (minimum : 8 ∣ d → MinimumBound d)
    (modular : 8 ∣ d → d < 1000 → ModularInput d (Space d))
    (mellin : 8 ∣ d → 1000 ≤ d → LargeInput d)
    (examples : d = 8 ∨ d = 24 → ∃ u : ℝ, 0 < u ∧ Matched d u) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) := by
  have hp : 0 < d := by omega
  by_cases h : d = 8 ∨ d = 24
  · obtain ⟨u,hu,hx⟩ := examples h
    exact ⟨cohn_elkies d hp r hr,fun _ => h,fun _ =>
      sharp_of_matched (comparison d hp r hr) (matched_scaled d u r hu hr hx)⟩
  refine classification_from_inputs d hd r hr (comparison d hp r hr)
    (low_inputs_scaled d r hr low) ?_ modular mellin (fun he => (h he).elim)
  intro h5 he
  have hg := grid_of_extraction d hp r hr he (extract h5)
  have hm := dense_grid_minimum d hp hg (minimum (dense_grid_eight d hp hg))
  obtain ⟨S,hs,hden,hgrid⟩ := hg
  have hu := unitRadius_pos d
  have hl := lp_unit d hp
  refine ⟨(hullZ S : Set (Space d)),⟨⟨0,(hullZ S).zero_mem⟩⟩,unitRadius d,hu,
    fun x => hullZ_even hgrid x.property,?_,hm,hl⟩
  exact grid_poisson hp hu hs hden hl hgrid

#print axioms dense_grid_eight
#print axioms dense_grid_minimum
#print axioms grid_of_extraction
#print axioms classification_reduced

end Sharpness.Packing
