import GeoCut

/-! Nonnegative linear combinations preserve every interior cut inequality. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Boundary
variable {δ B : ℝ} {t : Finset (Space d)}

variable {F G : Space d → ℝ}

theorem Good.zero (r : ℝ) (f : Space d → ℂ) : Good r f (fun _ => 0) :=
  ⟨continuous_const,1,one_pos,fun _ _ _ _ _ _ _ => by simp [cut]⟩

theorem Good.add (h : Good r f F) (k : Good r f G) :
    Good r f (fun u => F u + G u) := by
  obtain ⟨hf,A,ha,hu⟩ := h
  obtain ⟨hg,B,hb,hv⟩ := k
  refine ⟨hf.add hg,A+B,by positivity,?_⟩
  intro R a s p t ht hn
  have hF := hu _ _ _ p _ ht (fun x hx =>
    ball_subset_ball (by linarith : R-(A+B) ≤ R-A) (hn x hx))
  have hG := hv _ _ _ p _ ht (fun x hx =>
    ball_subset_ball (by linarith : R-(A+B) ≤ R-B) (hn x hx))
  simpa only [cut,sum_add_distrib] using add_nonneg hF hG

theorem Good.scale (h : Good r f F) {c : ℝ} (hc : 0 ≤ c) :
    Good r f (fun u => c * F u) := by
  obtain ⟨hf,A,ha,hu⟩ := h
  refine ⟨continuous_const.mul hf,A,ha,?_⟩
  intro R a s p t ht hn
  simpa only [cut,mul_sum] using mul_nonneg hc (hu _ _ _ p _ ht hn)

theorem Good.sum {ι : Type} (b : Finset ι) (K : ι → Space d → ℝ)
    (h : ∀ j ∈ b, Good r f (K j)) : Good r f (fun u => ∑ j ∈ b, K j u) := by
  classical
  induction b using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Good.zero r f
  | @insert j b hj ih =>
    have hj' := h j (mem_insert_self _ _)
    have h' := ih (fun i hi => h i (mem_insert_of_mem hi))
    simp only [sum_insert hj]
    exact hj'.add h'

theorem bound_on (h : Good r f F) (R : ℝ) (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space d, ‖x‖ ≤ R → F x ≤ C := by
  have hn : (closedBall (0 : Space d) R).Nonempty := ⟨0,mem_closedBall_self hr.le⟩
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).exists_isMaxOn hn h.1.continuousOn
  exact ⟨1+|F z|,by positivity,fun x hx =>
    (hz (show x ∈ closedBall 0 R by rwa [mem_closedBall,dist_zero_right])).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))⟩

#print axioms Good.sum
#print axioms bound_on
end Boundary
end Sharpness.Packing
