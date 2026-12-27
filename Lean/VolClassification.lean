import VolScale
import EightAndTwentyFour

/-! Sharpness for the physical sphere packing fraction, including both exact optimal fractions. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Volume
open HalfMass Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


def bound (d : ℕ) (r : ℝ) := oneBall d r * ENNReal.ofReal (LP d r)

theorem classification (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    optimum d r ≤ bound d r ∧ (optimum d r = bound d r ↔ d = 8 ∨ d = 24) := by
  rw [optimum_eq d hr,bound,ball_cancel d hr]
  obtain ⟨hl,he⟩ := Packing.classification d hd r hr
  exact ⟨mul_le_mul' le_rfl hl,he⟩

theorem sharp_value (hd : d = 8 ∨ d = 24) (r : ℝ) (hr : 0 < r) :
    optimum d r = oneBall d (radius d) := by
  rw [scale d hr (radius_pos d),optimum_eq d (radius_pos d),(MagicBridge.units hd).2,mul_one]

theorem eight (r : ℝ) (hr : 0 < r) : optimum 8 r = ENNReal.ofReal (π^4 / 384) :=
  (sharp_value (Or.inl rfl) r hr).trans one_eight

theorem twenty_four (r : ℝ) (hr : 0 < r) :
    optimum 24 r = ENNReal.ofReal (π^12 / ↑(Nat.factorial 12)) :=
  (sharp_value (Or.inr rfl) r hr).trans one_twenty_four

theorem strict_gap (hd : 3 ≤ d) (h8 : d ≠ 8) (h24 : d ≠ 24) (hr : 0 < r) :
    optimum d r < bound d r := by
  obtain ⟨hl,he⟩ := classification d hd r hr
  exact lt_of_le_of_ne hl fun h => (he.mp h).elim h8 h24


#print axioms classification
#print axioms sharp_value
#print axioms eight
#print axioms twenty_four
#print axioms strict_gap
end Sharpness.Packing.Volume
