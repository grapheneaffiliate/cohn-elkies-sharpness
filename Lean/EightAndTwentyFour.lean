import ExpExclude
import Combined

/-!
# Sharpness of the Euclidean Cohn–Elkies bound in dimensions at least three

The number density is a supremum over all separated sets. The upper
bound is an infimum over feasible radial Schwartz functions. Neither
extremum is required to have a witness attaining its value.
-/
set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing

/-- The two optima agree exactly in dimensions 8 and 24. -/
theorem eight_and_twenty_four (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24 :=
  ⟨Window.necessary hd hr,fun h => MagicBridge.sharp h r hr⟩

/-- The general bound and the classification, for every positive separation. -/
theorem classification (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
    (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) :=
  ⟨cohn_elkies d (by omega) r hr,eight_and_twenty_four d hd r hr⟩

/-- All other dimensions in range have a strict gap even after optimization. -/
theorem strict_gap_iff (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    density d r < ENNReal.ofReal (LP d r) ↔ d ≠ 8 ∧ d ≠ 24 := by
  obtain ⟨hle,he⟩ := classification d hd r hr
  rw [lt_iff_le_and_ne,and_iff_right hle,Ne,he,not_or]

theorem sharp_eight_witness : density 8 1 = ENNReal.ofReal (LP 8 1) :=
  (eight_and_twenty_four 8 (by decide) 1 one_pos).mpr (.inl rfl)

theorem sharp_twenty_four_witness : density 24 1 = ENNReal.ofReal (LP 24 1) :=
  (eight_and_twenty_four 24 (by decide) 1 one_pos).mpr (.inr rfl)

theorem strict_sixteen (r : ℝ) (hr : 0 < r) :
    density 16 r < ENNReal.ofReal (LP 16 r) :=
  (strict_gap_iff 16 (by decide) r hr).mpr (by decide)

#print axioms eight_and_twenty_four
#print axioms classification
#print axioms strict_gap_iff
#print axioms sharp_eight_witness
#print axioms sharp_twenty_four_witness
#print axioms strict_sixteen
end Sharpness.Packing
