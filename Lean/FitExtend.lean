import FitWalk
import Mathlib.MeasureTheory.Function.L2Space

/-! Bounded extension of the graph field by nearest centers and cutoff. -/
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

def ext (P : Params) (s : Finset (Space d)) (p : Space d) (R : ℝ)
    (w : Space d → Space d) (z : Space d) :=
  (ball p (4*R)).indicator (fun y =>
    cut p R P.r (nearest s y) • w (nearest s y)) z

theorem ext_meas (P : Params) (s : Finset (Space d)) (p : Space d) (R : ℝ)
    (w : Space d → Space d) : Measurable (ext P s p R w) :=
  ((sample s).comp (fun y => cut p R P.r y • w y)).indicator measurableSet_ball

theorem ext_bound (g : Good P s p (6*R)) (hR : 4*P.r ≤ R)
    (hw : ∀ x ∈ window s p (6*R), ‖w x‖ ≤ 1) (z : Space d) :
    ‖ext P s p R w z‖ ≤ 1 := by
  have hr := P.hr
  by_cases hz : z ∈ ball p (4*R)
  · rw [ext,Set.indicator_of_mem hz,norm_smul]
    obtain ⟨hx,hz'⟩ := g.near (z:=z) (mem_ball.mpr (by linarith [mem_ball.mp hz]))
    have h := hw _ (in_window.mpr ⟨hx,by
      linarith only [mem_ball.mp hz,hR,hr,hz',dist_triangle (nearest s z) z p,
        dist_comm z (nearest s z)]⟩)
    rw [Real.norm_eq_abs,cut,weight,abs_of_nonneg (clamp_nn _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (clamp_le _)).trans h
  · simp [ext,hz]

theorem ext_lp (g : Good P s p (6*R)) (hR : 4*P.r ≤ R)
    (hw : ∀ x ∈ window s p (6*R), ‖w x‖ ≤ 1) :
    MemLp (ext P s p R w) 2 volume := by
  have hm := ext_meas P s p R w
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have hh : Integrable ((ball p (4*R)).indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  refine hh.mono' (hm.norm.pow_const 2).aestronglyMeasurable (.of_forall fun z => ?_)
  by_cases hz : z ∈ ball p (4*R)
  · rw [Set.indicator_of_mem hz,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (ext_bound g hR hw z) 2
  · simp [ext,hz]

theorem inside (g : Good P s p (6*R)) (hR : 4*P.r ≤ R)
    (hz : z ∈ ball p (5*R)) :
    ext P s p R w z = cut p R P.r (nearest s z) • w (nearest s z) := by
  have hr := P.hr
  by_cases hv : z ∈ ball p (4*R)
  · exact Set.indicator_of_mem hv _
  obtain ⟨_,he⟩ := g.near (z:=z) (mem_ball.mpr (by linarith [mem_ball.mp hz]))
  have hn : nearest s z ∉ ball p (2*R+P.r) := by
    intro h
    exact hv (mem_ball.mpr (by linarith [mem_ball.mp h,dist_triangle z (nearest s z) p]))
  rw [ext,Set.indicator_of_notMem hv,cut,weight_outer (by linarith) hn,zero_smul]

theorem core (g : Good P s p (6*R)) (hR : 4*P.r ≤ R) (hz : z ∈ ball p R) :
    ext P s p R w z = w (nearest s z) := by
  have hr := P.hr
  obtain ⟨_,he⟩ := g.near (z:=z) (mem_ball.mpr (by linarith [mem_ball.mp hz]))
  have h₀ : nearest s z ∈ ball p (2*R+P.r-R) := mem_ball.mpr (by
    linarith only [he,mem_ball.mp hz,dist_comm z (nearest s z),dist_triangle (nearest s z) z p])
  rw [inside g hR (z:=z) (mem_ball.mpr (by linarith [mem_ball.mp hz])),cut,
    weight_inner (by linarith) h₀,one_smul]

#print axioms ext_lp
#print axioms core
end Extension
end Sharpness.Packing.Rigid
