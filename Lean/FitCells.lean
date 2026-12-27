import FitBudget

/-! Transfer a positive integral to samples using disjoint balls. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

theorem sample_sum {ι : Type*} (s : Finset ι) (pt : ι → Space d) (q : ι → ℝ)
    {a : ℝ} (ha : 0 < a) {E : Space d → ℝ} (hi : IntegrableOn E (ball c R))
    (hn : ∀ z, 0 ≤ E z) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a+a ≤ dist (pt i) (pt j))
    (hb : ∀ i ∈ s, ball (pt i) a ⊆ ball c R) (he : ∀ i ∈ s, ∀ z ∈ ball (pt i) a, q i ≤ E z) :
    a^d * vol d 1 * ∑ i ∈ s, q i ≤ ∫ z in ball c R, E z := by
  classical
  let g (i : ι) := (ball (pt i) a).indicator (fun _ => q i)
  have hg (i : ι) (_ : i ∈ s) : IntegrableOn (g i) (ball c R) :=
    (integrableOn_const measure_ball_lt_top.ne).indicator measurableSet_ball
  have hu (z : Space d) : ∑ i ∈ s, g i z ≤ E z := by
    by_cases hx : ∃ i ∈ s, z ∈ ball (pt i) a
    · obtain ⟨i,hi',hz⟩ := hx
      rw [sum_eq_single_of_mem i hi']
      · rw [show g i z = q i from Set.indicator_of_mem hz _]
        exact he i hi' z hz
      · intro j hj hne
        exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (ball_disjoint_ball (hd i hi' j hj hne.symm)) hz) _
    · push Not at hx
      rw [sum_eq_zero (fun i hi' => show g i z = 0 from Set.indicator_of_notMem (hx i hi') _)]
      exact hn _
  have ht := setIntegral_mono_on (integrable_finsetSum _ hg) hi measurableSet_ball (fun z _ => hu z)
  have eq (i : ι) (hi' : i ∈ s) :
      (∫ z in ball c R, g i z) = a^d * vol d 1 * q i := by
    unfold g
    rw [setIntegral_indicator measurableSet_ball,Set.inter_eq_right.mpr (hb i hi'),
      setIntegral_const,ball_vol _ ha,smul_eq_mul]
  rw [integral_finsetSum _ hg,sum_congr rfl eq,← mul_sum] at ht
  exact ht

#print axioms sample_sum
end Sharpness.Packing.Rigid
