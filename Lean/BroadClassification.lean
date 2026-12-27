import LpoOptimal
import Verified

/-! The equality classification for continuous integrable tests, including attainment. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

/-- Attainment and dimension classification with neither symmetry nor rapid decay
required of the auxiliary function. -/
theorem broad_classification (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    IsLeast (quotients d r) (LP d r) ∧
    optimum d r = LP d r ∧
    density d r ≤ ENNReal.ofReal (optimum d r) ∧
    (density d r = ENNReal.ofReal (optimum d r) ↔ d = 8 ∨ d = 24) := by
  have hp : 0 < d := by omega
  refine ⟨minimum hp hr,optimum_eq_lp hp hr,?_⟩
  rw [optimum_eq_lp hp hr]
  exact classification d hd r hr

/-- Even equality with one specific test is possible exactly in the same dimensions. -/
theorem exact_test (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    (∃ f : Space d → ℂ, Test r f ∧
       density d r = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re)) ↔ d = 8 ∨ d = 24 := by
  obtain ⟨hl,he⟩ := classification d hd r hr
  constructor
  · rintro ⟨f,hf,h⟩
    exact he.mp (le_antisymm hl (h.symm ▸ ENNReal.ofReal_le_ofReal
      ((le_div_iff₀ hf.pos).mpr (hf.bound hr))))
  intro h
  obtain ⟨f,hf,hq⟩ := attained (d:=d) (by omega) hr
  exact ⟨f,hf,by rw [hq];exact he.mpr h⟩

theorem eight_test : ∃ f : Space 8 → ℂ, Test 1 f ∧
    density 8 1 = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re) :=
  (exact_test 8 (by decide) 1 one_pos).mpr (.inl rfl)

theorem leech_test : ∃ f : Space 24 → ℂ, Test 1 f ∧
    density 24 1 = ENNReal.ofReal ((f 0).re / (𝓕 f 0).re) :=
  (exact_test 24 (by decide) 1 one_pos).mpr (.inr rfl)

theorem strict_sixteen : density 16 1 < ENNReal.ofReal (optimum 16 1) := by
  obtain ⟨_,_,hl,he⟩ := broad_classification 16 (by decide) 1 one_pos
  exact lt_of_le_of_ne hl (fun h => by have := he.mp h; omega)

#print axioms broad_classification
#print axioms exact_test
#print axioms eight_test
#print axioms leech_test
#print axioms strict_sixteen

end Sharpness.Packing.Extension
