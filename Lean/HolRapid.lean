import HolTrace

/-! Lipschitz variation of a Schwartz amplitude with the original summable weight. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

variable {e : Space d} {t s₁ : ℝ} {φ : 𝓢(Space d,ℂ)}

theorem wt_local (h : dist y x ≤ 1) :
    wt y ≤ 2^(d+2)*wt x := by
  have ha : 1+‖x‖ ≤ 2*(1+‖y‖) := by
    rw [dist_eq_norm] at h
    linarith only [norm_le_norm_add_norm_sub y x,h,norm_nonneg y]
  unfold wt
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ha _

theorem rapid_change (φ : 𝓢(Space d,ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Space d, dist x y ≤ 1 →
      ‖φ y-φ x‖ ≤ C*wt x*dist x y := by
  obtain ⟨D,hD,h⟩ := rapid_all φ (d+2) 1
  refine ⟨D*2^(d+2),by positivity,fun x y hxy => ?_⟩
  rw [dist_comm,dist_eq_norm]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun z _ => φ.differentiable z) ?_ (convex_closedBall x 1)
    (mem_closedBall_self zero_le_one) (by rwa [mem_closedBall,dist_comm])
  intro z hz
  have hh : ‖fderiv ℝ φ z‖ ≤ D*wt z := by
    rw [wt,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm,← norm_iteratedFDeriv_one]
    exact h z
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (wt_local (mem_closedBall.mp hz)) hD.le)

theorem height_change (he : ‖e‖ = 1) (x y : Space d) :
    |⟪e,y⟫-⟪e,x⟫| ≤ dist x y := by
  rw [← inner_sub_right,dist_comm,dist_eq_norm]
  simpa only [he,one_mul] using abs_real_inner_le_norm e (y-x)

#print axioms rapid_change
end Boundary
end Sharpness.Packing.Horizon
