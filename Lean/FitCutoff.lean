import FitGreen

/-! Localization of the energy identity with a Lipschitz weight. -/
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

namespace Localization

def cut (p : Space d) (R r : ℝ) := weight R (2*R+r) p

def fee (p : Space d) (R r : ℝ) (w : Space d → Space d) (x : Space d) :=
  if dist x p < 3*R then (r/R)^2 * ‖w x‖^2 else 0

theorem fee_nn (p : Space d) (R r : ℝ) (w : Space d → Space d) (x : Space d) :
    0 ≤ fee p R r w x := by
  unfold fee
  split <;> positivity

theorem cut_vanish (hR : 0 < R) (hy : dist x y = r) (hr : 2*r ≤ R)
    (hx : ¬ dist x p < 3*R) : cut p R r x = cut p R r y := by
  have hx' : x ∉ ball p (2*R+r) := mt mem_ball.mp (by linarith)
  have hy' : y ∉ ball p (2*R+r) := mt mem_ball.mp (by linarith [dist_triangle x y p])
  rw [cut,weight_outer hR hx',weight_outer hR hy']

theorem edge_fee (hR : 0 < R) (hr : 2*r ≤ R) (hy : dist x y = r) (w : Space d → Space d) :
    (cut p R r x - cut p R r y)^2 * ⟪w x,w y⟫ ≤ fee p R r w x + fee p R r w y := by
  by_cases hh : cut p R r x = cut p R r y
  · rw [hh,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact add_nonneg (fee_nn _ _ _ _ _) (fee_nn _ _ _ _ _)
  have hx := of_not_not (mt (cut_vanish (p:=p) hR hy hr) hh)
  have hy' := of_not_not (mt (cut_vanish (p:=p) hR ((dist_comm _ _).trans hy) hr)
    (Ne.symm hh))
  have hw : |cut p R r x - cut p R r y| ≤ r / R := by
    apply (weight_le hR _ x y p).trans
    exact (min_le_right _ _).trans_eq (by rw [← dist_eq_norm,hy])
  have hi : ⟪w x,w y⟫ ≤ ‖w x‖^2 + ‖w y‖^2 := by
    nlinarith only [(abs_le.mp (abs_real_inner_le_norm (w x) (w y))).2,
      sq_nonneg (‖w x‖ - ‖w y‖),sq_nonneg ‖w x‖,sq_nonneg ‖w y‖]
  rw [fee,ite_eq_left hx,fee,ite_eq_left hy',← mul_add,← sq_abs (cut _ _ _ _ - cut _ _ _ _)]
  exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw 2) (by positivity))

theorem cut_row (hR : 0 < R) (hr : 0 < r) (hx : x ∈ window s p R)
    (w : Space d → Space d) :
    row r s (fun y => cut p R r y • w y) x = row r s w x := by
  apply sum_congr rfl
  intro y hy
  have h₁ : x ∈ ball p (2*R+r-R) :=
    mem_ball.mpr (by linarith only [(in_window.mp hx).2,hr])
  have h₂ : y ∈ ball p (2*R+r-R) := mem_ball.mpr (by
    linarith only [(in_window.mp hx).2,(mem_contacts.mp hy).2,dist_triangle y x p,dist_comm y x])
  simp only [cut,weight_inner hR h₁,weight_inner hR h₂,one_smul,one_smul]

#print axioms edge_fee
end Localization
end Sharpness.Packing.Rigid
