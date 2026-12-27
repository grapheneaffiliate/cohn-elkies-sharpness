import StbRamp

/-! Continuous approximations to the counting functions are uniformly bounded at every fixed radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem observe_ramp {R : ℝ} (n : ℕ) (he : (s : Set (Space d)) = S ∩ ball 0 R) :
    observe S (ramp d R n) = ∑ x ∈ s, ramp d R n x := by
  unfold observe
  rw [tsum_eq_sum (s:=s)]
  · exact Finset.sum_congr rfl fun x hx => Set.indicator_of_mem (he.subset hx).1 _
  intro x hx
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h]
    apply ramp_vanish
    exact le_of_not_gt fun h' => hx (he.symm.subset ⟨h,by simpa [mem_ball] using h'⟩)
  exact Set.indicator_of_notMem h _

theorem from_ramp (hr : 0 < r) (U : Config d r) (R : ℝ) :
    ∀ᶠ n in atTop, observe U.pts (ramp d R n) = number U.pts R := by
  obtain ⟨s,he,hn⟩ := count_finite hr U.sep R
  have h : ∀ᶠ n in atTop, ∀ x ∈ (s : Set (Space d)), ramp d R n x = 1 := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro x hx
    exact ramp_one (by simpa [mem_ball] using (he.subset hx).2)
  filter_upwards [h] with n hu
  rw [observe_ramp n he,Finset.sum_congr rfl (show ∀ x ∈ s, ramp d R n x = 1 from hu),
    Finset.sum_const,nsmul_eq_mul,hn,mul_one]

theorem ramp_bound (hr : 0 < r) (R : ℝ) (d : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ V : Config d r, ‖observe V.pts (ramp d R n)‖ ≤ C := by
  obtain ⟨C,_,h⟩ := window_cap (d:=d) hr R
  refine ⟨C,fun n V => ?_⟩
  obtain ⟨s,he,_⟩ := count_finite hr V.sep R
  have hs : Separated r (s : Set (Space d)) := fun _ hx _ hy hne =>
    V.sep (he.subset hx).1 (he.subset hy).1 hne
  rw [observe_ramp n he]
  calc
    _ ≤ ∑ x ∈ s, ‖ramp d R n x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ramp_range n R x).1]
      exact (ramp_range n R x).2
    _ = s.card := by simp
    _ ≤ C := h 0 s hs fun _ hx => (he.subset hx).2

theorem expected_counts (hr : 0 < r) (μ : Measure (Config d r)) [IsFiniteMeasure μ]
    (R : ℝ) :
    Tendsto (fun n => ∫ V, observe V.pts (ramp d R n) ∂μ) atTop
      (𝓝 (∫ V, number V.pts R ∂μ)) := by
  obtain ⟨C,hC⟩ := ramp_bound hr R d
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (continuous_observe hr (ramp_continuous d R n)
      (ramp_compact d R n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all μ (hC n)) ?_
  exact ae_of_all _ fun V => tendsto_const_nhds.congr' ((from_ramp hr V R).mono fun _ h => h.symm)

#print axioms observe_ramp
#print axioms from_ramp
#print axioms ramp_bound
#print axioms expected_counts
end Sharpness.Packing.Stability
