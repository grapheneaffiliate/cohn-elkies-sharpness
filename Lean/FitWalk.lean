import FitSample

/-! Path energy bounds and the energy of the field after cutoff. -/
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

theorem full_energy (g : Good P s p (3*R)) (h : Harmonic P.r s w p (3*R))
    (hR : 2*P.r ≤ R) :
    R^2 * (∑ x ∈ s, row P.r s (fun y => cut p R P.r y • w y) x) ≤
    cost P d * mass (window s p (3*R)) w := by
  have hr := P.hr
  have hp : 0 < R := by linarith
  have hθ (x : Space d) (hx : x ∈ s) (he : cut p R P.r x ≠ 0) : HarmonicAt P.r s w x := by
    have hx' : x ∈ ball p (2*R+P.r) := by
      by_contra hn
      exact he (weight_outer hp hn)
    exact h _ (in_window.mpr ⟨hx,by linarith [mem_ball.mp hx']⟩)
  rw [green hθ]
  refine (mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun _ _ => sum_le_sum fun _ hy =>
    edge_fee (p:=p) hp hR (mem_contacts.mp hy).2 w) (sum_fee g p R w)) (sq_nonneg R)).trans_eq ?_
  unfold cost
  field_simp

theorem square_sub (u v z : Space d) :
    ‖u-v‖^2 ≤ 2*‖u-z‖^2 + 2*‖z-v‖^2 := by
  have h : ‖u-v‖ ≤ ‖u-z‖ + ‖z-v‖ := by
    simpa only [dist_eq_norm] using dist_triangle u z v
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖u-z‖-‖z-v‖)]

theorem walk_bound {n : ℕ} (hr : 0 < r) (k : Walk r s x n y)
    (h : ∀ z ∈ s, dist z x ≤ n*r → row r s w z ≤ B) (hB : 0 ≤ B) :
    ‖w x - w y‖^2 ≤ 4^n * B := by
  induction k with
  | start _ => simp [hB]
  | @step n y z k hz he ih =>
    have hl : (n:ℝ)*r ≤ (↑(n+1 : ℕ):ℝ)*r := by push_cast;linarith
    have h1 := ih (fun _ h' he' => h _ h' (he'.trans hl))
    have h2 : ‖w y - w z‖^2 ≤ B := by
      rcases he with e|e
      · simp [e,hB]
      · exact (single_le_sum (f:=fun v => ‖w y - w v‖^2) (fun _ _ => sq_nonneg _)
          (mem_contacts.mpr ⟨hz,e⟩)).trans (h y k.endpoints.2 ((k.near hr).trans hl))
    have h3 : B ≤ 4^n * B := le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num))
    rw [pow_succ (4:ℝ) n]
    linarith only [square_sub (w x) (w z) (w y),h1,h2,h3]

#print axioms full_energy
#print axioms walk_bound
end Sharpness.Packing.Rigid
