import VolOccupy
import Sharpness.CEDensityScale
import Sharpness.ExPoissonExamples

/-! At positive separations the physical packing fraction is scale invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Volume
open HalfMass Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem ball_scale (d : ℕ) (r : ℝ) (ha : 0 < a) :
    oneBall d (a*r) = ENNReal.ofReal (a^d) * oneBall d r := by
  have hd : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hb : ball (0 : Space d) (a*r/2) = a • ball (0 : Space d) (r/2) := by
    rw [smul_ball ha.ne',smul_zero,Real.norm_of_nonneg ha.le,mul_div_assoc]
  unfold oneBall
  rw [hb,Measure.addHaar_smul_of_nonneg volume ha.le,hd]

theorem scale (d : ℕ) (hr : 0 < r) (ha : 0 < a) : optimum d r = optimum d a := by
  rw [optimum_eq d hr,optimum_eq d ha,density_scale d r a hr ha]
  have h : oneBall d r = ENNReal.ofReal ((r/a)^d) * oneBall d a := by
    simpa only [div_mul_cancel₀ _ ha.ne'] using ball_scale d a (div_pos hr ha)
  rw [h,mul_assoc,mul_left_comm]

theorem one_eight : oneBall 8 (radius 8) = ENNReal.ofReal (π^4 / 384) := by
  unfold oneBall
  rw [radius_eight,InnerProductSpace.volume_ball_of_dim_even (k := 4) (by simp [Space])]
  have h : 0 ≤ Real.sqrt 2 / 2 := by positivity
  rw [← ENNReal.ofReal_pow h,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_pow,show Module.finrank ℝ (Space 8) = 2*4 from by simp [Space],pow_mul,Real.sq_sqrt (by norm_num)]
  norm_num [Nat.factorial]
  ring

theorem one_twenty_four : oneBall 24 (radius 24) =
    ENNReal.ofReal (π^12 / ↑(Nat.factorial 12)) := by
  unfold oneBall
  rw [radius_twenty_four,InnerProductSpace.volume_ball_of_dim_even (k := 12) (by simp [Space])]
  simp


#print axioms ball_scale
#print axioms scale
#print axioms one_eight
#print axioms one_twenty_four
end Sharpness.Packing.Volume
