import FitExtend

/-! One spatial envelope controls all shifts shorter than the contact distance. -/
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
namespace Extension

def watch (P : Params) := (P.N : ℝ)*P.r+2*P.r

theorem watch_pos (P : Params) : 0 < watch P := by
  have := P.hr
  unfold watch
  positivity

def envelope (P : Params) (s : Finset (Space d)) (w : Space d → Space d) (z : Space d) :=
  ∑ x ∈ s, (ball x (watch P)).indicator (fun _ => row P.r s w x) z

theorem env_nonneg (P : Params) (s : Finset (Space d)) (w : Space d → Space d) (z : Space d) :
    0 ≤ envelope P s w z :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => row_nn _ _ _ _) _

theorem env_row (hx : x ∈ s) (hz : dist z x < watch P) (w : Space d → Space d) :
    row P.r s w x ≤ envelope P s w z := by
  have e : (ball x (watch P)).indicator (fun _ => row P.r s w x) z = row P.r s w x :=
    Set.indicator_of_mem (mem_ball.mpr hz) _
  exact e.symm.trans_le (single_le_sum (f:=fun y =>
    (ball y (watch P)).indicator (fun _ => row P.r s w y) z)
    (fun _ _ => Set.indicator_nonneg (fun _ _ => row_nn _ _ _ _) _) hx)

theorem env_int (P : Params) (s : Finset (Space d)) (w : Space d → Space d) :
    Integrable (envelope P s w) ∧
    (∫ z, envelope P s w z) = (watch P)^d * vol d 1 * ∑ x ∈ s, row P.r s w x := by
  have hi (x : Space d) (_ : x ∈ s) :
      Integrable ((ball x (watch P)).indicator (fun _ => row P.r s w x)) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold envelope
  rw [integral_finsetSum _ hi,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [integral_indicator measurableSet_ball,setIntegral_const,ball_vol x (watch_pos _),smul_eq_mul]

theorem env_near (g : Good P s p (6*R)) (hR : 4*P.r ≤ R)
    (hx : x ∈ ball p (5*R)) (hy : y ∈ ball p (5*R)) (he : dist x y ≤ P.r) :
    ‖ext P s p R w x - ext P s p R w y‖^2 ≤
      4^P.N * envelope P s (fun z => cut p R P.r z • w z) x := by
  have hr := P.hr
  obtain ⟨hx',hu⟩ := g.near (z:=x) (mem_ball.mpr (by linarith [mem_ball.mp hx]))
  obtain ⟨hy',hv⟩ := g.near (z:=y) (mem_ball.mpr (by linarith [mem_ball.mp hy]))
  have hw := g.paths _ (in_window.mpr ⟨hx',by
    linarith only [hu,mem_ball.mp hx,hR,hr,dist_triangle (nearest s x) x p,
      dist_comm x (nearest s x)]⟩) _ hy' (by
    linarith only [hu,hv,he,dist_comm x (nearest s x),dist_triangle (nearest s x) x y,
      dist_triangle (nearest s x) y (nearest s y)])
  rw [inside g hR hx,inside g hR hy]
  refine walk_bound (w:=fun z => cut p R P.r z • w z) hr hw (fun z hz hd =>
    env_row hz ?_ _) (env_nonneg _ _ _ _)
  unfold watch
  linarith only [hd,hu,hr,dist_triangle x (nearest s x) z,dist_comm (nearest s x) z]

#print axioms env_near
#print axioms env_int
end Extension
end Sharpness.Packing.Rigid
