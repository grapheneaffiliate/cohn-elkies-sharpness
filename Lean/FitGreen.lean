import FitInterior

/-! An exact energy identity on a finite contact network. -/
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
variable {r : ℝ} {η : Space d → ℝ}

def row (r : ℝ) (s : Finset (Space d)) (w : Space d → Space d) (x : Space d) :=
  ∑ y ∈ contacts r s x, ‖w x - w y‖^2

def energy (r : ℝ) (s : Finset (Space d)) (w : Space d → Space d) (p : Space d) (R : ℝ) :=
  ∑ x ∈ window s p R, row r s w x

theorem row_nn (r : ℝ) (s : Finset (Space d)) (w : Space d → Space d) (x : Space d) :
    0 ≤ row r s w x := sum_nonneg (fun _ _ => sq_nonneg _)

theorem contacts_comm (s : Finset (Space d)) (r : ℝ) (F : Space d → Space d → ℝ) :
    (∑ x ∈ s, ∑ y ∈ contacts r s x, F y x) =
      ∑ x ∈ s, ∑ y ∈ contacts r s x, F x y := by
  simp only [contacts,sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [dist_comm]

def flux (η : Space d → ℝ) (w : Space d → Space d) (x y : Space d) :=
  (η x)^2 * ⟪w x,w x-w y⟫

theorem one_edge (η : Space d → ℝ) (w : Space d → Space d) (x y : Space d) :
    ‖η x • w x - η y • w y‖^2 =
      (η x - η y)^2 * ⟪w x,w y⟫ + flux η w x y + flux η w y x := by
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right]
  simp only [flux,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm (w x) (w y)]
  ring

theorem green (h : ∀ x ∈ s, η x ≠ 0 → HarmonicAt r s w x) :
    (∑ x ∈ s, row r s (fun y => η y • w y) x) =
      ∑ x ∈ s, ∑ y ∈ contacts r s x, (η x - η y)^2 * ⟪w x,w y⟫ := by
  have hh : ∑ x ∈ s, ∑ y ∈ contacts r s x, flux η w x y = 0 := by
    apply sum_eq_zero
    intro x hx
    unfold flux
    rw [← mul_sum,← _root_.inner_sum]
    by_cases e : η x = 0
    · simp [e]
    have hf := h x hx e
    unfold HarmonicAt at hf
    simp [hf]
  simp only [row,one_edge,sum_add_distrib]
  rw [contacts_comm s r (flux η w),hh,add_zero,add_zero]

#print axioms green
end Sharpness.Packing.Rigid
