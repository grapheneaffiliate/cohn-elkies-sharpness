import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Converting the low-dimensional inequalities to a common normalization

At separation 2 the packing fraction is the center density times the volume
of a unit ball. The published numerical lower and upper bounds enter only
as explicit hypotheses on real numbers B and D. The volume, lower bound
for π, and both strict separation margins are proved here.
-/

set_option autoImplicit false

open scoped Real
open MeasureTheory

namespace Sharpness.LowRanks

noncomputable def ballVolume (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

theorem volume_three : ballVolume 3 = π * 4 / 3 := by
  rw [ballVolume, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]

theorem volume_four : ballVolume 4 = π ^ 2 / 2 := by
  rw [ballVolume, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp),
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]

theorem pi_lower : 314159 / 100000 < π := by linarith [Real.pi_gt_d6]

theorem margin_three :
    2892742151 / 7500000000000 <
      ballVolume 3 * (18398089 / 10^8) - 770271 / 10^6 := by
  rw [volume_three]
  linarith [pi_lower]

theorem margin_four :
    2388058006260541 / 2000000000000000000 <
      ballVolume 4 * (12914461 / 10^8) - 636108 / 10^6 := by
  rw [volume_four]
  linarith [pow_lt_pow_left₀ pi_lower (by norm_num) (show (2 : ℕ) ≠ 0 by decide)]

private theorem compare {v D B L U m : ℝ} (hv : 0 < v) (hm : 0 < m)
    (gap : m < v * L - U) (hB : L < B) (hD : v * D ≤ U) : D < B := by
  have h : v * D < v * L := lt_of_le_of_lt hD (by linarith)
  exact ((mul_lt_mul_iff_right₀ hv).mp h).trans hB

theorem three (D B : ℝ) (hB : 18398089 / 10^8 < B)
    (hD : ballVolume 3 * D ≤ 770271 / 10^6) : D < B :=
  compare (by rw [volume_three]; positivity) (by norm_num) margin_three hB hD

theorem four (D B : ℝ) (hB : 12914461 / 10^8 < B)
    (hD : ballVolume 4 * D ≤ 636108 / 10^6) : D < B :=
  compare (by rw [volume_four]; positivity) (by norm_num) margin_four hB hD

/-- This numerical witness checks compatibility of the comparison inputs.
It makes no claim that the chosen values are optimal densities. -/
theorem witness :
    let D : ℝ := 1 / 8
    let B : ℝ := 1 / 5
    18398089 / 10^8 < B ∧ ballVolume 3 * D ≤ 770271 / 10^6 ∧
    12914461 / 10^8 < B ∧ ballVolume 4 * D ≤ 636108 / 10^6 := by
  dsimp
  rw [volume_three, volume_four]
  refine ⟨by norm_num, ?_, by norm_num, ?_⟩
  · linarith [Real.pi_lt_d4]
  · linarith [pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (show (2 : ℕ) ≠ 0 by decide)]

/-- Raising the four-dimensional upper bound to 0.638 admits equality.
This is a counterexample to the weakened implication on the input numbers. -/
theorem weakened_four :
    ∃ D B : ℝ, 12914461 / 10^8 < B ∧ ballVolume 4 * D ≤ 638000 / 10^6 ∧ D = B := by
  refine ⟨1292 / 10000, 1292 / 10000, by norm_num, ?_, rfl⟩
  rw [volume_four]
  linarith [pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le (show (2 : ℕ) ≠ 0 by decide)]

#print axioms volume_three
#print axioms volume_four
#print axioms pi_lower
#print axioms margin_three
#print axioms margin_four
#print axioms three
#print axioms four
#print axioms witness
#print axioms weakened_four

end Sharpness.LowRanks
