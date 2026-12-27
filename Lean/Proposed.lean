import Adapter
import ImportedTests

/-! Joint source, requiring a single Lean/Mathlib version for both projects. -/
set_option autoImplicit false
namespace Sharpness.Packing.MagicBridge
variable {d : ℕ}

theorem tests (hd : d = 8 ∨ d = 24) : ApproachingTests d :=
  tests_of_raw raw_eight raw_twenty_four hd

theorem units (hd : d = 8 ∨ d = 24) :
    LP d (radius d) = 1 ∧ density d (radius d) = 1 :=
  examples_unit_of_tests hd (tests hd)

theorem sharp (hd : d = 8 ∨ d = 24) (r : ℝ) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) :=
  sharp_of_raw raw_eight raw_twenty_four hd r hr

#print axioms tests
#print axioms units
#print axioms sharp
end Sharpness.Packing.MagicBridge
