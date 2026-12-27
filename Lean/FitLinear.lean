import FitColumns

/-! Each directional difference has a common linear first-order approximation in L². -/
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

def predictor (i : Ix) := columns (fun j => D X i (basis d j))

variable (hr : Tendsto (fun n => (X n).R) atTop atTop)
include hr

theorem finite (x : Space d) (t : Finset (Fin d)) :
    Tendsto (fun i => D X i (∑ j ∈ t, ⟪basis d j,x⟫ • basis d j) -
      ∑ j ∈ t, ⟪basis d j,x⟫ • D X i (basis d j)) both (𝓝 0) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    have hu := additive X hr (⟪basis d b,x⟫ • basis d b) (∑ j ∈ t, ⟪basis d j,x⟫ • basis d j)
    have hb' := real_line X hr (basis d b) ⟪basis d b,x⟫
    unfold LinearAt at hb'
    have h₁ := (hu.add hb').add ih
    rw [zero_add,zero_add] at h₁
    refine h₁.congr fun i => ?_
    rw [sum_insert hb,sum_insert hb]
    abel

theorem predict (x : Space d) :
    Tendsto (fun i => D X i x - predictor X i x) both (𝓝 0) := by
  refine (finite X hr x univ).congr fun i => ?_
  rw [basis_sum,predictor,columns_apply]

theorem predictor_cap :
    ∀ᶠ i in both, ‖predictor X i‖ ≤ (d:ℝ) * (2*State.K P d) := by
  filter_upwards [(mesh hr).eventually (gt_mem_nhds zero_lt_one)] with i hi
  unfold predictor
  apply (columns_norm _).trans
  have he : (d:ℝ)*(2*State.K P d) = ∑ _j : Fin d, 2*State.K P d := by simp
  rw [he]
  refine sum_le_sum fun j _ => (Dle X i (basis d j)).trans ?_
  rw [basis_unit,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (State.Kpos _ _).le

#print axioms predict
#print axioms predictor_cap
end Tangent
end Sharpness.Packing.Rigid
