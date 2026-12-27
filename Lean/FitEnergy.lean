import FitCutoff

/-! Caccioppoli's inequality for a vector field on the finite network. -/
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

open Sharpness.Packing.Rigid.Localization

theorem sum_fee (g : Good P s c L) (p : Space d) (R : ℝ) (w : Space d → Space d) :
    (∑ x ∈ s, ∑ y ∈ contacts P.r s x, (fee p R P.r w x + fee p R P.r w y)) ≤
      2 * 3^d * ((P.r/R)^2 * mass (window s p (3*R)) w) := by
  have e : ∑ x ∈ s, fee p R P.r w x = (P.r/R)^2 * mass (window s p (3*R)) w := by
    rw [mass,window,mul_sum,sum_filter]
    rfl
  have h1 : (∑ x ∈ s, ∑ _y ∈ contacts P.r s x, fee p R P.r w x) ≤
      3^d * ∑ x ∈ s, fee p R P.r w x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (degree_le g x) (fee_nn _ _ _ _ _)
  simp only [sum_add_distrib]
  rw [contacts_comm s P.r (fun x _ => fee p R P.r w x),← e]
  linarith only [h1]

def cost (P : Params) (d : ℕ) := 2 * 3^d * P.r^2

theorem cost_pos (P : Params) (d : ℕ) : 0 < cost P d := by
  have hr := P.hr
  unfold cost
  positivity

theorem caccioppoli (g : Good P s p (3*R)) (h : Harmonic P.r s w p (3*R))
    (hR : 2*P.r ≤ R) :
    R^2 * energy P.r s w p R ≤ cost P d * mass (window s p (3*R)) w := by
  have hr := P.hr
  have hp : 0 < R := by linarith
  let θ := cut p R P.r
  have hθ (x : Space d) (hx : x ∈ s) (he : θ x ≠ 0) : HarmonicAt P.r s w x := by
    have hx' : x ∈ ball p (2*R+P.r) := by
      by_contra hn
      exact he (weight_outer hp hn)
    exact h _ (in_window.mpr ⟨hx,by linarith [mem_ball.mp hx']⟩)
  have he : energy P.r s w p R ≤ 2 * 3^d * ((P.r/R)^2 * mass (window s p (3*R)) w) := by
    calc
      _ = ∑ x ∈ window s p R, row P.r s (fun y => θ y • w y) x :=
        sum_congr rfl (fun x hx => (cut_row hp hr hx w).symm)
      _ ≤ ∑ x ∈ s, row P.r s (fun y => θ y • w y) x :=
        sum_le_sum_of_subset_of_nonneg (window_sub _ _ _) (fun _ _ _ => row_nn _ _ _ _)
      _ ≤ _ := by
        rw [green hθ]
        exact le_trans (sum_le_sum fun _ _ => sum_le_sum fun _ hy =>
          edge_fee (p:=p) hp hR (mem_contacts.mp hy).2 w) (sum_fee g p R w)
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg R)).trans_eq ?_
  unfold cost
  field_simp

#print axioms caccioppoli
end Sharpness.Packing.Rigid
