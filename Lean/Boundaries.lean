import CheckedChain
import Sharpness.LiTarget

/-! A parameterized reduction with the two finite tables exposed.
The main theorem is proved separately in EightAndTwentyFour. -/
set_option autoImplicit false

namespace Sharpness.Packing
open MagicBridge

theorem classification_certificates (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (h₃ : d = 3 → Li.Target 3 53 89 (18398089 / 10^8))
    (h₄ : d = 4 → Li.Target 4 30 66 (12914461 / 10^8))
    (u₃ : d = 3 → LowRanks.ballVolume 3 * (density 3 2).toReal ≤ 770271 / 10^6)
    (u₄ : d = 4 → LowRanks.ballVolume 4 * (density 4 2).toReal ≤ 636108 / 10^6)
    (grid : 5 ≤ d → d ≠ 8 → d ≠ 24 → GridSelection d)
    (modular : 8 ∣ d → d < 1000 → d ≠ 8 → d ≠ 24 → ModularInput d (Space d))
    (h₈ : RawTest 8 (Real.sqrt 2)) (h₂₄ : RawTest 24 2) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
      (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) :=
  classification_remaining d hd r hr (Li.low_inputs d h₃ h₄ u₃ u₄) grid modular
    (tests_of_raw h₈ h₂₄)

#print axioms classification_certificates
end Sharpness.Packing
