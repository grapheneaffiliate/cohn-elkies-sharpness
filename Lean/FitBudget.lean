import FitFubini

/-! The local defect including the cost of transferring samples to the vertices. -/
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
variable (Y : State d P) (i : Ix) (z : Space d)

def length := Y.R * h i
theorem length_pos : 0 < length Y i := mul_pos Y.pos (hpos i)
theorem length_inv : (length Y i)⁻¹ = N i * Y.R⁻¹ := by
  rw [length,h,mul_inv,inv_inv,mul_comm]

def bill := J Y i z + (length Y i)⁻¹ * A2 Y i z
theorem bill_nn : 0 ≤ bill Y i z :=
  add_nonneg (J_nn _ _ _) (mul_nonneg (inv_nonneg.mpr (length_pos _ _).le) (A2_nn _ _ _))

variable (X : ℕ → State d P) (hr : Tendsto (fun n => (X n).R) atTop atTop)
include hr
theorem growing : Tendsto (fun i => length (X i.2) i) both atTop := by
  have h₀ : Tendsto (fun i => (length (X i.2) i)⁻¹) both (𝓝 0) := by
    simp_rw [length_inv]
    exact mesh hr
  refine tendsto_atTop.mpr fun b => ?_
  have hb : 0 < |b|+1 := by positivity
  filter_upwards [h₀.eventually (gt_mem_nhds (inv_pos.mpr hb))] with j hj
  exact ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)).trans
    ((inv_lt_inv₀ (length_pos _ _) hb).mp hj).le

theorem J_limit : Tendsto (fun i => ∫ z, J (X i.2) i z) both (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp := vpos d
  let a := Real.sqrt (ε/(2*vol d 1))
  have ha : 0 < a := by unfold a;positivity
  have ha' : vol d 1 * a^2 = ε/2 := by
    unfold a
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  filter_upwards [J_small X hr ha] with i hi
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun z => J_nn _ _ z)]
  exact hi.2.trans_lt (by linarith)

theorem A_limit :
    Tendsto (fun i => ∫ z, A2 (X i.2) i z) both
      (𝓝 (d * ∑ j, (rate X (basis d j))^2)) := by
  simp_rw [fun i => (A_int X i).2]
  exact (tendsto_finsetSum _ fun j _ => (Dlimit X hr (basis d j)).pow 2).const_mul _

theorem bill_int : ∀ᶠ i in both, Integrable (bill (X i.2) i) := by
  filter_upwards [J_small X hr zero_lt_one] with i hi
  exact hi.1.add ((A_int X i).1.const_mul _)

theorem bill_limit : Tendsto (fun i => ∫ z, bill (X i.2) i z) both (𝓝 0) := by
  have hb := (J_limit X hr).add ((mesh hr).mul (A_limit X hr))
  rw [zero_mul,zero_add] at hb
  refine hb.congr' ?_
  filter_upwards [J_small X hr zero_lt_one] with i hi
  unfold bill
  rw [integral_add hi.1 ((A_int X i).1.const_mul _),integral_const_mul,length_inv]

#print axioms bill_limit
#print axioms growing
end Tangent
end Sharpness.Packing.Rigid
