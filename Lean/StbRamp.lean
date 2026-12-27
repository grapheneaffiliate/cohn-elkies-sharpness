import StbLaw
import Sharpness.CECap

/-! Continuous cutoffs approaching open-ball counts, including atoms on the boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

def ramp (d : ℕ) (R : ℝ) (n : ℕ) (x : Space d) : ℝ :=
  min 1 (((n:ℝ)+1)*cone 0 R x)

theorem ramp_continuous (d : ℕ) (R : ℝ) (n : ℕ) : Continuous (ramp d R n) :=
  continuous_const.min (continuous_const.mul (cone_continuous 0 R))

theorem ramp_range (n : ℕ) (R : ℝ) (x : Space d) :
    0 ≤ ramp d R n x ∧ ramp d R n x ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg (by positivity) (le_max_right _ _)),min_le_left _ _⟩

theorem ramp_vanish (n : ℕ) (x : Space d) (hx : R ≤ ‖x‖) : ramp d R n x = 0 := by
  simp [ramp,cone,dist_zero_right,max_eq_right (sub_nonpos.mpr hx)]

theorem ramp_compact (d : ℕ) (R : ℝ) (n : ℕ) : HasCompactSupport (ramp d R n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (ramp_vanish n x h.le)

theorem ramp_one (hx : ‖x‖ < R) : ∀ᶠ n in atTop, ramp d R n x = 1 := by
  have he := sub_pos.mpr hx
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(R-‖x‖))
  filter_upwards [eventually_ge_atTop m] with n hn
  have hh : 1 ≤ ((n:ℝ)+1)*(R-‖x‖) := (div_le_iff₀ he).mp
    (by linarith [show (m:ℝ) ≤ n by exact_mod_cast hn])
  simpa only [ramp,cone,dist_zero_right,max_eq_left he.le] using min_eq_left hh

theorem ramp_integral (d : ℕ) (R : ℝ) :
    Tendsto (fun n => ∫ x, ramp d R n x) atTop (𝓝 (vol d R)) := by
  let F : Space d → ℝ := (ball 0 R).indicator fun _ => 1
  have h : Integrable F := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have hi : (∫ x, F x) = vol d R := by
    rw [show F = (ball (0 : Space d) R).indicator (fun _ => (1:ℝ)) from rfl,
      integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [← hi]
  apply tendsto_integral_of_dominated_convergence F
    (fun n => (ramp_continuous d R n).aestronglyMeasurable) h
  · intro n
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (ramp_range n R x).1]
    by_cases hx : x ∈ ball (0 : Space d) R
    · rw [show F x = 1 from Set.indicator_of_mem hx _]
      exact (ramp_range n R x).2
    rw [show F x = 0 from Set.indicator_of_notMem hx _]
    exact (ramp_vanish n x (by simpa [mem_ball] using hx)).le
  apply ae_of_all
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ ball (0 : Space d) R
  · rw [show F x = 1 from Set.indicator_of_mem hx _]
    exact (ramp_one (by simpa [mem_ball] using hx : ‖x‖ < R)).mono fun _ h1 => h1.symm
  rw [show F x = 0 from Set.indicator_of_notMem hx _]
  exact Eventually.of_forall fun n => (ramp_vanish n x (by simpa [mem_ball] using hx)).symm

#print axioms ramp_continuous
#print axioms ramp_range
#print axioms ramp_vanish
#print axioms ramp_compact
#print axioms ramp_one
#print axioms ramp_integral
end Sharpness.Packing.Stability
