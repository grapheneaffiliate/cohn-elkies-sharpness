import FitContact

/-! On average the linear approximation has vanishing longitudinal displacement. -/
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

def C₅ (P : Params) (d : ℕ) (ε : ℝ) :=
  (2*C₄ P d+2*P.r^2+P.r*ε⁻¹*C₄ P d)

theorem matrix_control (hY : Long Y) (hh : h i ≤ 1/2) (hz : ‖z‖ ≤ 1/2)
    (hL : 12*P.r ≤ length Y i) (hl : 1 ≤ length Y i) (ht : 12*P.T ≤ length Y i)
    {ε : ℝ} (he : 0 < ε) (hv : ‖v‖ ≤ 1) :
    P.η * |⟪A Y i z v,v⟫| ≤ P.r * ε + C₅ P d ε * bill Y i z := by
  have hR := Y.pos
  have hr := P.hr
  have hC := C₄pos P d
  have hD := bill_nn Y i z
  have hR' : 1 ≤ Y.R := hl.trans (mul_le_of_le_one_right hR.le (by linarith))
  obtain ⟨t,h₀,h₁⟩ := clean hh hz hL hl ht
  refine probe Y.good h₀ _ (by unfold C₅;positivity) ?_ hv
  intro x hx y hy hxy
  have hh' := edge_strain hR' hC.le hD (norm_cost hh z)
    (hY x (in_window.mp hx).1 y hy hxy) (h₁ x hx y hy hxy) he
  rwa [← dist_eq_norm,hxy] at hh'

def C₆ (P : Params) := (1+P.r/P.η)

theorem C₆pos (P : Params) : 0 < C₆ P := by
  have := P.hr
  have := P.hη
  unfold C₆
  positivity

theorem local_strain (hY : Long Y) (hh : h i ≤ 1/2) (hz : ‖z‖ ≤ 1/2)
    (hL : 12*P.r ≤ length Y i) (hl : 1 ≤ length Y i) (ht : 12*P.T ≤ length Y i)
    {ε : ℝ} (he : 0 < ε) (hv : ‖v‖ ≤ 1) :
    |⟪V Y i z v,v⟫| ≤ C₆ P * ε + (C₅ P d ε / P.η) * bill Y i z + ε⁻¹ * error Y i z v := by
  have h1 := matrix_control hY hh hz hL hl ht he hv
  have h2 := abs_real_inner_le_norm (V Y i z v-A Y i z v) v
  rw [inner_sub_left] at h2
  have h3 := h2.trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have h4 := young he (show ‖V Y i z v - A Y i z v‖^2 ≤ error Y i z v from le_rfl)
  have h5 := abs_sub_le ⟪V Y i z v,v⟫ ⟪A Y i z v,v⟫ 0
  rw [sub_zero,sub_zero] at h5
  have h6 := (le_div_iff₀ P.hη).mpr ((mul_comm _ _).trans_le h1)
  unfold C₆
  exact h5.trans ((add_le_add (h3.trans h4) h6).trans_eq (by ring))

#print axioms matrix_control
#print axioms local_strain
end Tangent
end Sharpness.Packing.Rigid
