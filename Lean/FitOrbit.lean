import FitZoom

/-! The metric of translates is stationary, with a uniform bound for microscopic steps. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

abbrev Hilbert (d : ℕ) := Lp (Space d) 2 (volume : Measure (Space d))

theorem L2norm {f : Space d → Space d} (h : MemLp f 2 volume) :
    ‖h.toLp f‖^2 = ∫ z, ‖f z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with z hz
  rw [hz,real_inner_self_eq_norm_sq]

namespace State
variable (X : State d P)

theorem translate_lp (x : Space d) : MemLp (fun z => X.field (z+x)) 2 volume :=
  X.field_lp.comp_measurePreserving (measurePreserving_add_right volume x)

def orbit (x : Space d) : Hilbert d := (X.translate_lp x).toLp _

theorem orbit_dist (x y : Space d) :
    ‖X.orbit x - X.orbit y‖^2 = ∫ z, ‖X.field (z+x) - X.field (z+y)‖^2 := by
  unfold orbit
  rw [← MemLp.toLp_sub,L2norm]
  rfl

theorem stationary (x y z : Space d) :
    ‖X.orbit (x+z) - X.orbit (y+z)‖ = ‖X.orbit x - X.orbit y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [orbit_dist,orbit_dist,
    ← integral_add_right_eq_self (fun t => ‖X.field (t+x) - X.field (t+y)‖^2) z]
  apply integral_congr_ae
  exact .of_forall fun t => by
    dsimp only
    rw [show t+(x+z) = t+z+x by abel,show t+(y+z) = t+z+y by abel]

theorem micro (x : Space d) (hx : X.R * ‖x‖ ≤ P.r) :
    ‖X.orbit x - X.orbit 0‖ ≤ Real.sqrt (stepConst d P) / X.R := by
  have hR := X.pos
  let F (z : Space d) := ‖X.raw (z+X.R • x) - X.raw z‖^2
  have he : ‖X.orbit x - X.orbit 0‖^2 = (X.R^d)⁻¹ * (∫ z, F z) := by
    rw [orbit_dist]
    have he' (z : Space d) : ‖X.field (z+x) - X.field (z+0)‖^2 =
        F (X.R • z + X.p) := by
      simp only [F,field,realPoint,smul_add,add_zero]
      rw [show X.R • z + X.R • x + X.p = X.R • z + X.p + X.R • x by abel]
    simp_rw [he']
    rw [Measure.integral_comp_smul_of_nonneg volume (fun u => F (u+X.p)) X.R (hR:=hR.le),
      integral_add_right_eq_self F X.p,show Module.finrank ℝ (Space d) = d by simp [Space],
      smul_eq_mul]
  rw [le_div_iff₀ hR,Real.le_sqrt (by positivity) (by
    unfold stepConst
    have := Extension.watch_pos P
    have := cost_pos P d
    have := vpos d
    have := P.hr
    positivity),mul_pow,he]
  have hr : X.R^2 * (∫ z, F z) ≤ stepConst d P * X.R^d := X.raw_cost _
    (by rwa [norm_smul,Real.norm_eq_abs,abs_of_pos hR])
  field_simp
  linarith only [hr]

#print axioms stationary
#print axioms micro
end State
end Sharpness.Packing.Rigid
