import Sharpness.CEDensityScale
import Sharpness.CEContact
import Sharpness.CEProof

/-!
# Transport from one normalization to every positive separation

The published low-dimensional estimates only enter at separation two.
Sharp witness pairs are rescaled as actual competitors and actual sets.
-/

set_option autoImplicit false
open scoped Pointwise
namespace Sharpness.Packing

theorem low_inputs_scaled (d : ℕ) (r : ℝ) (hr : 0 < r)
    (hl : LowInputs d 2) : LowInputs d r := by
  have ht : 0 < (2 : ℝ) := by norm_num
  constructor
  · rintro rfl
    have h := hl.1 rfl
    rw [← lp_scale 3 r 2 hr ht, ← density_scale_real 3 r 2 hr ht]
    simpa using h
  · rintro rfl
    have h := hl.2 rfl
    rw [← lp_scale 4 r 2 hr ht, ← density_scale_real 4 r 2 hr ht]
    simpa using h

theorem matched_scaled (d : ℕ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (h : Matched d r) : Matched d s := by
  obtain ⟨S, hS, t, ht, hle⟩ := h
  refine ⟨(s/r) • S, separated_scale hr hs hS, (r/s)^d * t,
    ratio_scale d r s hr hs ht, ?_⟩
  rw [upper_scale S (div_pos hs hr), ← inv_pow, inv_div,
    ENNReal.ofReal_mul (pow_pos (div_pos hr hs) d).le]
  exact mul_le_mul_right hle _

theorem equality_scale (d : ℕ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    density d s = ENNReal.ofReal (LP d s) := by
  rw [density_scale d r s hr hs, he, lp_scale d r s hr hs,
    ENNReal.ofReal_mul (pow_pos (div_pos hr hs) d).le]

#print axioms low_inputs_scaled
#print axioms matched_scaled
#print axioms equality_scale

end Sharpness.Packing
