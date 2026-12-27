import GeoConnect

/-! Uniform comparison of a ball with its interior using a continuous cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Strain
variable {L T δ : ℝ} {c y z : Space d}

def clamp (u : ℝ) := max 0 (min 1 u)
def weight (L T : ℝ) (c x : Space d) := clamp ((T-dist x c)/L)
def modWeight (L : ℝ) (x : Space d) := min 1 (‖x‖/L)

theorem clamp_nn (u : ℝ) : 0 ≤ clamp u := le_max_left _ _
theorem clamp_le (u : ℝ) : clamp u ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clamp_lip (u v : ℝ) : |clamp u - clamp v| ≤ |u-v| := by
  have aux (a b : ℝ) : clamp a - clamp b ≤ |a-b| := by
    have h := le_abs_self (a-b)
    have h₀ := abs_nonneg (a-b)
    unfold clamp
    rw [sub_le_iff_le_add,max_le_iff]
    constructor
    · exact add_nonneg h₀ (le_max_left _ _)
    rcases le_total 1 b with he|he
    · rw [min_eq_left he,max_eq_right zero_le_one]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left h₀)
    rw [min_eq_right he]
    exact (min_le_right _ _).trans ((sub_le_iff_le_add.mp h).trans
      (add_le_add le_rfl (le_max_right _ _)))
  exact abs_le.mpr ⟨by linarith only [aux v u,abs_sub_comm u v],aux u v⟩

theorem weight_le (hL : 0 < L) (T : ℝ) (z x c : Space d) :
    |weight L T c z - weight L T c x| ≤ modWeight L (z-x) := by
  apply le_min
  · unfold weight
    rw [abs_le]
    constructor
    · linarith only [clamp_nn ((T-dist z c)/L),clamp_le ((T-dist x c)/L)]
    · linarith only [clamp_nn ((T-dist x c)/L),clamp_le ((T-dist z c)/L)]
  apply (clamp_lip _ _).trans
  rw [← sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_pos hL,← dist_eq_norm]
  exact div_le_div_of_nonneg_right ((abs_dist_sub_le x z c).trans_eq (dist_comm _ _)) hL.le

theorem weight_inner (hL : 0 < L) (hz : z ∈ ball c (T-L)) :
    weight L T c z = 1 := by
  have h : 1 ≤ (T-dist z c)/L := (one_le_div hL).mpr (by linarith only [mem_ball.mp hz])
  rw [weight,clamp,min_eq_left h,max_eq_right zero_le_one]

theorem weight_outer (hL : 0 < L) (hz : z ∉ ball c T) :
    weight L T c z = 0 := by
  have h : (T-dist z c)/L ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt (mt mem_ball.mpr hz))) hL.le
  rw [weight,clamp,max_eq_left ((min_le_right _ _).trans h)]

def modErr (L : ℝ) (f : Space d → ℂ) (x : Space d) := modWeight L x * ‖f x‖

theorem mod_bound (hL : 0 < L) (f : Space d → ℂ) (x : Space d) :
    ‖modErr L f x‖ ≤ ‖f x‖ := by
  have hx : 0 ≤ modWeight L x := le_min zero_le_one (by positivity)
  rw [modErr,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx (norm_nonneg _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)

theorem mod_int (hL : 0 < L) (hf : IntegrableOptimizer r f) : Integrable (modErr L f) := by
  have h := hf.cont
  exact hf.int.norm.mono' (by unfold modErr modWeight;fun_prop)
    (.of_forall (mod_bound hL f))

theorem mod_limit (hf : IntegrableOptimizer r f) :
    Tendsto (fun L : ℝ => ∫ x, modErr L f x) atTop (𝓝 0) := by
  have hc := hf.cont
  suffices h : Tendsto (fun L : ℝ => ∫ x, modErr L f x) atTop
      (𝓝 (∫ _x : Space d, (0:ℝ))) by simpa only [integral_zero] using h
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (.of_forall fun _ => by unfold modErr modWeight;fun_prop) ?_ hf.int.norm ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact .of_forall (mod_bound hL f)
  · refine .of_forall fun x => ?_
    have h : Tendsto (fun L : ℝ => ‖x‖/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [modErr,modWeight,min_eq_right zero_le_one,zero_mul] using!
      ((tendsto_const_nhds (x:=(1:ℝ))).min h).mul (tendsto_const_nhds (x:=‖f x‖))

#print axioms weight_le
#print axioms mod_limit
end Strain
end Sharpness.Packing
