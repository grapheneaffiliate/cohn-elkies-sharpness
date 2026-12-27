import SosUpper3
import SosUpper4

/-! Strictness in the first two dimensions of the classification. -/
set_option autoImplicit false
namespace Sharpness.Packing

theorem low_estimates (d : ℕ) : LowInputs d 2 :=
  Li.from_upper d (fun _ => CdLS.D3.upper.le) (fun _ => CdLS.D4.upper.le)

theorem strict_low {d : ℕ} (hd : d = 3 ∨ d = 4) (r : ℝ) (hr : 0 < r) :
    density d r < ENNReal.ofReal (LP d r) := by
  rcases hd with rfl|rfl
  · exact CdLS.D3.strict r hr
  · exact CdLS.D4.strict r hr

theorem five_le_of_sharp {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    (h : density d r = ENNReal.ofReal (LP d r)) : 5 ≤ d := by
  by_contra h'
  exact (strict_low (d:=d) (by omega) r hr).ne h

#print axioms low_estimates
#print axioms strict_low
#print axioms five_le_of_sharp
end Sharpness.Packing
