import FitState

/-! Scale motion to the unit ball and measure translates in a Hilbert space. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}
variable {w : Space d → Space d} {a M : ℝ}
open Sharpness.Packing.Rigid.Localization

namespace State
variable (X : State d P)
open Extension

def realPoint (z : Space d) := X.R • z + X.p
def field (z : Space d) := X.raw (X.realPoint z)

theorem point_dist (x y : Space d) :
    dist (X.realPoint x) (X.realPoint y) = X.R * dist x y := by
  rw [realPoint,realPoint,dist_add_right,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos X.pos,← dist_eq_norm]

theorem point_rad (x : Space d) : dist (X.realPoint x) X.p = X.R * ‖x‖ := by
  simpa [realPoint] using X.point_dist x 0

theorem field_meas : Measurable X.field :=
  (ext_meas P X.s X.p X.R X.w).comp (show Measurable X.realPoint by
    unfold realPoint
    fun_prop)

theorem field_bound (z : Space d) : ‖X.field z‖ ≤ 1 :=
  ext_bound X.good X.large X.bound _

theorem field_lp : MemLp X.field 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm X.field_meas.aestronglyMeasurable]
  have hh : Integrable ((ball (0 : Space d) 4).indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  refine hh.mono' (X.field_meas.norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => ?_)
  by_cases hz : z ∈ ball (0 : Space d) 4
  · rw [Set.indicator_of_mem hz,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (X.field_bound z) 2
  · have hn : X.realPoint z ∉ ball X.p (4*X.R) := by
      rw [mem_ball,X.point_rad,mul_comm (4:ℝ),mul_lt_mul_iff_right₀ X.pos]
      simpa only [mem_ball,dist_zero_right] using hz
    simp [field,raw,Extension.ext,hn,hz]

def stepConst (d : ℕ) (P : Params) :=
  4^P.N * ((watch P)^d * vol d 1) * (cost P d * (8/P.r)^d)

theorem raw_cost (u : Space d) (hu : ‖u‖ ≤ P.r) :
    X.R^2 * (∫ z, ‖X.raw (z+u) - X.raw z‖^2) ≤ stepConst d P * X.R^d := by
  have hlp : MemLp X.raw 2 volume := ext_lp X.good X.large X.bound
  have hi : Integrable (fun z => ‖X.raw (z+u) - X.raw z‖^2) := by
    have hi' := (hlp.comp_measurePreserving (measurePreserving_add_right volume u)).sub hlp
    exact (memLp_two_iff_integrable_sq_norm hi'.aestronglyMeasurable).mp hi'
  obtain ⟨hi',he⟩ := env_int P X.s X.vertex
  have h : ∀ z, ‖X.raw (z+u) - X.raw z‖^2 ≤ 4^P.N * Extension.envelope P X.s X.vertex z := by
    intro z
    rw [norm_sub_rev]
    exact X.raw_step (by simpa [dist_eq_norm] using hu)
  have hb := integral_mono hi (hi'.const_mul (4^P.N : ℝ)) h
  rw [integral_const_mul,he] at hb
  have hp := vpos d
  have hr := watch_pos P
  unfold stepConst
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg X.R),
    mul_le_mul_of_nonneg_left X.total
      (by positivity : 0 ≤ (4:ℝ)^P.N * ((watch P)^d * vol d 1))]

#print axioms raw_cost
#print axioms field_lp
end State
end Sharpness.Packing.Rigid
