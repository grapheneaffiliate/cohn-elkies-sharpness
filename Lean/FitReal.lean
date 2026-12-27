import FitRational

/-! The uniform increment estimate promotes homogeneity to all real scalars. -/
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
variable (X : ℕ → State d P)
variable (hr : Tendsto (fun n => (X n).R) atTop atTop)
include hr

theorem rate_le (x : Space d) : rate X x ≤ State.K P d * ‖x‖ := by
  have hm := ((mesh hr).const_add ‖x‖).const_mul (State.K P d)
  rw [add_zero] at hm
  exact le_of_tendsto_of_tendsto (Dlimit X hr x) hm (.of_forall fun i => Dle X i x)

theorem diff_limit (x y : Space d) :
    Tendsto (fun i => ‖D X i x - D X i y‖) both (𝓝 (rate X (x-y))) :=
  (Dlimit X hr _).congr fun i => (Ddiff X i _ _).symm

theorem real_line (x : Space d) (a : ℝ) : LinearAt X x a := by
  have hk := State.Kpos P d
  let C := 2*State.K P d*‖x‖+1
  have hC : 0 < C := by unfold C; positivity
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a < a+ε/C by linarith [div_pos hε hC])
  have h₁ : |(q:ℝ)-a| * C < ε := by
    rw [abs_of_pos (sub_pos.mpr hq)]
    exact (lt_div_iff₀ hC).mp (by linarith)
  have h₂ : rate X (a • x - (q:ℝ) • x) + 0 + |(q:ℝ)-a| * rate X x < ε := by
    have h := rate_le X hr (a • x - (q:ℝ) • x)
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm] at h
    rw [← sub_smul]
    unfold C at h₁
    linarith only [h,h₁,abs_nonneg ((q:ℝ)-a),mul_le_mul_of_nonneg_left
      (rate_le X hr x) (abs_nonneg ((q:ℝ)-a))]
  have h₃ := tendsto_zero_iff_norm_tendsto_zero.mp
    (show Tendsto (fun i => D X i ((q:ℝ) • x) - (q:ℝ) • D X i x) both (𝓝 0)
      from rat_line X hr x q)
  have ht := ((diff_limit X hr (a • x) ((q:ℝ) • x)).add h₃).add
    ((Dlimit X hr x).const_mul |(q:ℝ)-a|)
  filter_upwards [ht.eventually (gt_mem_nhds h₂)] with i hi
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hi
  have he : ‖(q:ℝ) • D X i x - a • D X i x‖ = |(q:ℝ)-a| * ‖D X i x‖ := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((q:ℝ) • D X i x) _).trans
    (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) he.le)

#print axioms real_line
end Tangent
end Sharpness.Packing.Rigid
