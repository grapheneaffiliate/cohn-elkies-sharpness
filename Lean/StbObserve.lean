import StbLaw

/-! The mean of each local test is a finite sum. Padding removes its entire boundary error. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

def finiteView (s : Finset (Space d)) (hs : Separated r (s : Set (Space d))) : Config d r :=
  ⟨s,hs⟩

theorem finite_observe (s : Finset (Space d)) (x : Space d) (φ : Space d → ℝ) :
    observe (viewed x (s : Set (Space d))) φ = ∑ y ∈ s, φ (y-x) := by
  classical
  let t := s.image (fun y => y-x)
  unfold observe
  rw [tsum_eq_sum (s:=t)]
  · unfold t
    rw [Finset.sum_image sub_left_injective.injOn]
    exact Finset.sum_congr rfl fun y hy => Set.indicator_of_mem (relative
      (show y ∈ (s : Set (Space d)) from hy) x) φ
  intro y hy
  apply Set.indicator_of_notMem
  intro hv
  exact hy (Finset.mem_image.mpr ⟨y+x,hv,add_sub_cancel_right _ _⟩)

theorem padded_integral (y : Space d) {φ : Space d → ℝ}
    (hz : ∀ x, R ≤ ‖x‖ → φ x = 0) (hy : ‖y‖ + R ≤ T) :
    (∫ x in ball (0 : Space d) T, φ (y-x)) = ∫ x, φ x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,integral_sub_left_eq_self]
  intro x hx
  rw [mem_ball,dist_zero_right,not_lt] at hx
  apply hz
  linarith [dist_triangle x y 0,dist_eq_norm y x,dist_comm x y,dist_zero_right y,dist_zero_right x]

theorem exact_mean (hr : 0 < r) (hT : 0 < T)
    (hs : Separated r (s : Set (Space d))) (hb : ∀ y ∈ s, ‖y‖ + R ≤ T)
    {φ : Space d → ℝ} (hc : Continuous φ) (ht : HasCompactSupport φ)
    (hz : ∀ x, R ≤ ‖x‖ → φ x = 0) :
    (∫ V, observe V.pts φ ∂(law (finiteView s hs) hT : Measure (Config d r))) =
    (s.card:ℝ) / vol d T * ∫ x, φ x := by
  rw [law_integral _ hT (continuous_observe hr hc ht)]
  simp only [shift,finiteView,finite_observe]
  have hi (y : Space d) (_ : y ∈ s) :
      Integrable (fun x => φ (y-x)) (volume.restrict (ball 0 T)) := by
    have h : Continuous fun x => φ (y-x) := hc.comp (continuous_const.sub continuous_id)
    exact (h.continuousOn.integrableOn_compact (isCompact_closedBall 0 T)).mono_set
      ball_subset_closedBall
  rw [integral_finsetSum s hi,Finset.sum_congr rfl (fun y hy => padded_integral y hz (hb y hy)),
    Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms finite_observe
#print axioms padded_integral
#print axioms exact_mean
end Sharpness.Packing.Stability
