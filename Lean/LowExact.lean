import LowGoal
import LowTables

/-! Both finite dual lower bounds with no data hypotheses. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512
namespace Sharpness.Packing.Li
open Pack

theorem W3.objective : (18398089:ℝ)/10^8 <
    ((Real.sqrt 89 / 2)^3 / (((2^57)/2:ℕ):ℝ) * 18805507814054012835) / 53^3 := by
  have h : (943398113:ℝ)/100000000 < Real.sqrt 89 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  calc
    _ < (((943398113/100000000:ℝ)/2)^3 / (((2^57)/2:ℕ):ℝ) *
        18805507814054012835) / 53^3 := by norm_num
    _ ≤ _ := by gcongr

theorem W4.objective : (12914461:ℝ)/10^8 <
    ((Real.sqrt 66 / 2)^4 / (((2^57)/2:ℕ):ℝ) * 27686827223291923584) / 30^4 := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem target_three : Target 3 53 89 (18398089/10^8) := by
  exact of_packed (n:=27) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) W3.objective W3.mass W3.support W3.table W3.spectrum

theorem target_four : Target 4 30 66 (12914461/10^8) := by
  exact of_packed (n:=16) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) W4.objective W4.mass W4.support W4.table W4.spectrum

theorem lower_three : (18398089:ℝ)/10^8 < LP 3 2 := target_lower target_three
theorem lower_four : (12914461:ℝ)/10^8 < LP 4 2 := target_lower target_four

theorem from_upper (d : ℕ)
    (u₃ : d = 3 → LowRanks.ballVolume 3 * (density 3 2).toReal ≤ 770271 / 10^6)
    (u₄ : d = 4 → LowRanks.ballVolume 4 * (density 4 2).toReal ≤ 636108 / 10^6) :
    LowInputs d 2 :=
  low_inputs d (fun _ => target_three) (fun _ => target_four) u₃ u₄

#print axioms target_three
#print axioms target_four
#print axioms lower_three
#print axioms lower_four
#print axioms from_upper
end Sharpness.Packing.Li
