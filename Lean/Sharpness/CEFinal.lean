import Sharpness.CETest

/-! An unconditional necessary condition away from the even grid and
the precise conditional equality criterion for the density extrema. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ}

/-- If equality holds without the patch property then near-optimizers
must have small values away from the even grid in one fixed compact band. -/
theorem off_grid_obstruction (hd : 0 < d) (he : density d (unitRadius d) = 1)
    (hn : ¬ Patches d (unitRadius d)) :
    ∃ R ε : ℝ, unitRadius d < R ∧ 0 < ε ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/20 →
      (∃ f : 𝓢(Space d, ℂ), Feasible f (unitRadius d) ∧ cost f < 1 + δ^2/5) ∧
      ∀ f : 𝓢(Space d, ℂ), Feasible f (unitRadius d) → cost f < 1 + δ^2/5 →
        ∃ x : Space d, unitRadius d ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R ∧ ‖f x‖ ≤ δ*(f 0).re ∧
          ∀ m : ℕ, ε < |‖x‖^2 - 2*m| := by
  have hr := unitRadius_pos d
  have hl := lp_unit d hd
  have hnt : ¬ GridTest d (unitRadius d) :=
    fun h => hn (test_patches hd hr hl he h)
  unfold GridTest at hnt
  push Not at hnt
  obtain ⟨T,hT⟩ := hnt
  let R := max T (unitRadius d) + 1
  have hR : max T (unitRadius d) < R := lt_add_of_pos_right _ one_pos
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hR
  obtain ⟨ε,hε,h⟩ := hT R h₁
  refine ⟨R,ε,h₂,hε,?_⟩
  intro δ hp hu
  refine ⟨?_,fun f hf hcost => h δ f hp hu hf hcost⟩
  obtain ⟨f,hf,hc⟩ := near_test d hr (show 0 < δ^2/5 by positivity)
  rw [hl,mul_one] at hc
  exact ⟨f,hf,hc⟩

theorem grid_test_strict (hd : 0 < d) (hn : ¬ 8 ∣ d) (h : GridTest d (unitRadius d))
    (r : ℝ) (hr : 0 < r) : density d r < ENNReal.ofReal (LP d r) := by
  refine lt_of_le_of_ne (cohn_elkies d hd r hr) ?_
  intro he
  exact hn (patches_force hd (test_patches hd (unitRadius_pos d) (lp_unit d hd)
    ((sharp_iff_unit d hd r hr).mp he) h)).1

theorem classification_via_patches (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (low : LowInputs d 2)
    (patches : 5 ≤ d → density d (unitRadius d) = 1 → Patches d (unitRadius d))
    (minimum : 8 ∣ d → MinimumBound d)
    (modular : 8 ∣ d → d < 1000 → ModularInput d (Space d))
    (mellin : 8 ∣ d → 1000 ≤ d → LargeInput d)
    (examples : d = 8 ∨ d = 24 → ∃ u : ℝ, 0 < u ∧ Matched d u) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) := by
  have hp : 0 < d := by omega
  refine classification_reduced d hd r hr low ?_ minimum modular mellin examples
  intro h5 S hs he _ _ _
  apply (patches_iff_grid hp).mp
  apply patches h5
  have ht := unit_packing_iff d hp r hr
  exact (sharp_iff_unit d hp r hr).mp (ht.mpr ⟨S,hs,he⟩)

#print axioms off_grid_obstruction
#print axioms grid_test_strict
#print axioms classification_via_patches

end Sharpness.Packing
