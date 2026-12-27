import FitJetInt

/-! Transfer a uniform bound for each translation to a local mean square residual. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent

theorem sum_budget {E : Space d → Space d → ℝ} (hm : Measurable (Function.uncurry E))
    (hn : ∀ z v, 0 ≤ E z v) (hi : ∀ v, Integrable (fun z => E z v)) {M : ℝ}
    (hb : ∀ v ∈ ball (0 : Space d) 1, (∫ z, E z v) ≤ M) :
    Integrable (fun z => ∫ v in ball (0 : Space d) 1, E z v) ∧
      (∫ z, ∫ v in ball (0 : Space d) 1, E z v) ≤ vol d 1 * M := by
  let S := ball (0 : Space d) 1
  have hv : IntegrableOn (fun v => ∫ z, E z v) S := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hm.stronglyMeasurable.integral_prod_left (f:=E)).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_ball)] with v hv
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun z => hn _ _)]
    exact hb _ hv
  have hf : Integrable (Function.uncurry E) (volume.prod (volume.restrict S)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨.of_forall hi,?_⟩
    simp only [Function.uncurry,Real.norm_eq_abs,fun z v => abs_of_nonneg (hn z v)]
    exact hv
  refine ⟨hf.integral_prod_left,?_⟩
  rw [integral_integral_swap hf]
  have ht := setIntegral_mono_on hv
    (integrableOn_const (C:=M) measure_ball_lt_top.ne) measurableSet_ball hb
  rw [setIntegral_const,smul_eq_mul] at ht
  exact ht

def J (Y : State d P) (i : Ix) (z : Space d) :=
  ∫ v in ball (0 : Space d) 1, error Y i z v

theorem J_nn (Y : State d P) (i : Ix) (z : Space d) : 0 ≤ J Y i z :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem J_small (X : ℕ → State d P) (hr : Tendsto (fun n => (X n).R) atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in both, Integrable (J (X i.2) i) ∧
      (∫ z, J (X i.2) i z) ≤ vol d 1 * ε^2 := by
  filter_upwards [uniform X hr 1 he] with i hi
  refine sum_budget (error_meas _ _) (fun _ _ => sq_nonneg _) (fun v => (err_int X i v).1) ?_
  intro v hv
  rw [(err_int X i v).2]
  rw [mem_ball,dist_zero_right] at hv
  exact pow_le_pow_left₀ (norm_nonneg _) (hi v hv.le).le _

#print axioms J_small
end Tangent
end Sharpness.Packing.Rigid
