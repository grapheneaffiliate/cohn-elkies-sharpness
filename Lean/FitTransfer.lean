import FitCellCost

/-! Control both the values and the contact increments of the local affine residual. -/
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
variable {Y : State d P} {i : Ix} {u v : Space d}

def C₁ (P : Params) (d : ℕ) := 2 + vol d 1 * (2*(P.r/2)^2)
def C₂ (P : Params) (d : ℕ) := C₁ P d / ((P.r/2)^d * vol d 1)

theorem C₂pos (P : Params) (d : ℕ) : 0 < C₂ P d := by
  have := P.hr
  have := vpos d
  unfold C₂ C₁
  positivity

theorem localCost_int (Y : State d P) (i : Ix) (z : Space d) :
    IntegrableOn (localCost Y i z) (ball (0 : Space d) 1) ∧
      (∫ v in ball (0 : Space d) 1, localCost Y i z v) ≤ C₁ P d * bill Y i z := by
  have h₁ : IntegrableOn (fun v => 2*error Y i z v) (ball (0 : Space d) 1) :=
    (error_int Y i z).const_mul _
  let k := 2*(P.r/2)^2 * ((length Y i)⁻¹ * A2 Y i z)
  have h₂ : IntegrableOn (fun _ => k) (ball (0 : Space d) 1) :=
    integrableOn_const measure_ball_lt_top.ne
  refine ⟨h₁.add h₂,?_⟩
  unfold localCost
  rw [integral_add h₁ h₂,integral_const_mul,setIntegral_const,smul_eq_mul]
  change 2*J Y i z + vol d 1 * k ≤ _
  have hp := vpos d
  have hb := length_pos Y i
  have ha := A2_nn Y i z
  have hj := J_nn Y i z
  unfold C₁ bill k
  linarith only [show 0 ≤ vol d 1 * (2*(P.r/2)^2) * J Y i z by positivity,
    show 0 ≤ (length Y i)⁻¹ * A2 Y i z by positivity]

theorem transfer (hh : h i ≤ 1/2) (hz : ‖z‖ ≤ 1/2) (hL : P.r ≤ length Y i)
    (hl : 1 ≤ length Y i) :
    mass (localSet Y i z) (rem Y i z) ≤ C₂ P d * (length Y i)^d * bill Y i z := by
  obtain ⟨hi,hb⟩ := localCost_int Y i z
  have he := sample_sum (localSet Y i z) (coord Y i z) (fun x => ‖rem Y i z x‖^2)
    (rad_pos Y i) hi (localCost_nn Y i z) (fun _ hx _ hy => coord_sep hx hy)
    (fun _ hx => coord_ball hL hx) (fun _ hx _ hv => cell_cost hh hz hL hl hx hv)
  have hv := vpos d
  have hr := P.hr
  have hp := length_pos Y i
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos (rad_pos Y i) d) hv)
  refine (he.trans hb).trans_eq ?_
  unfold rad C₂
  rw [div_pow]
  field_simp

#print axioms transfer
end Tangent
end Sharpness.Packing.Rigid
