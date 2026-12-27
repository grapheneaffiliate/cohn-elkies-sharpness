import FitLinear

/-! Approximation uniform on every bounded set of increment vectors. -/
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
variable (hr : Tendsto (fun n => (X n).R) atTop atTop)
include hr

theorem uniform (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in both, ∀ x : Space d, ‖x‖ ≤ B →
      ‖D X i x - predictor X i x‖ < ε := by
  let K := State.K P d
  let C := (d:ℝ) * (2*K)
  let a := ε / (2*K + C + 1)
  have hk : 0 < K := State.Kpos P d
  have hc : 0 ≤ C := by unfold C;positivity
  have ha : 0 < a := by unfold a;positivity
  have he' : a * (2*K + C + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨t,_,ht,hh⟩ := (isCompact_closedBall (0:Space d) B).finite_cover_balls ha
  have hfit : ∀ᶠ i in both, ∀ y ∈ t, ‖D X i y - predictor X i y‖ < a := by
    rw [eventually_all_finite ht]
    intro y _
    exact (tendsto_zero_iff_norm_tendsto_zero.mp (predict X hr y)).eventually (gt_mem_nhds ha)
  filter_upwards [hfit, predictor_cap X hr, (mesh hr).eventually (gt_mem_nhds ha)] with i hi hu hm
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hh (show x ∈ closedBall (0:Space d) B by
    rw [mem_closedBall,dist_zero_right];exact hx))
  rw [mem_ball,dist_eq_norm] at hxy
  have h1 : ‖D X i x - D X i y‖ ≤ K*(a+a) := by
    rw [Ddiff]
    exact (Dle X _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hxy.le hm.le) hk.le)
  have h2 : ‖predictor X i y - predictor X i x‖ ≤ C*a := by
    rw [norm_sub_rev,← map_sub]
    exact ((predictor X i).le_opNorm (x-y)).trans (mul_le_mul hu hxy.le (norm_nonneg _) hc)
  linarith only [h1,h2,he',hi y hy,norm_sub_le_norm_sub_add_norm_sub (D X i x) (D X i y)
    (predictor X i x),norm_sub_le_norm_sub_add_norm_sub (D X i y) (predictor X i y)
    (predictor X i x)]

#print axioms uniform
end Tangent
end Sharpness.Packing.Rigid
