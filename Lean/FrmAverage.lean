import Sharpness.CEDual
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

/-! Averaging finite translated sums on a fundamental domain of a lattice of covolume one. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


theorem average [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : ZLattice.covolume L volume = 1)
    {f : Space 8 → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (a : ℝ)
    (h : ∀ x : Space 8, ∀ s : Finset L, ∑ v ∈ s, f ((v : Space 8)+x) ≤ a) :
    (∫⁻ x, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal a := by
  let b := Module.Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain b volume
  have hvol : volume F = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF, measureReal_def] at hc
    have ht : volume F ≠ ∞ := by intro e; simp [e] at hc
    rw [← ENNReal.ofReal_toReal ht, hc, ENNReal.ofReal_one]
  let g (v : L) (x : Space 8) := ENNReal.ofReal (f ((v:Space 8) + x))
  have hg (v : L) : Measurable (g v) := by unfold g; fun_prop
  have hsum (x : Space 8) : ∑' v : L, g v x ≤ ENNReal.ofReal a := by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    simpa only [g, ENNReal.ofReal_sum_of_nonneg (fun i _ => hn ((i : L).val+x))]
      using ENNReal.ofReal_le_ofReal (h x s)
  have : MeasurableVAdd L (Space 8) :=
    (inferInstance : MeasurableVAdd L.toAddSubgroup (Space 8))
  have : VAddInvariantMeasure L (Space 8) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space 8) volume)
  rw [hF.lintegral_eq_tsum'']
  change (∑' v : L, ∫⁻ x in F, g v x) ≤ _
  rw [← lintegral_tsum (fun v => (hg v).aemeasurable)]
  exact (lintegral_mono hsum).trans (by simp [hvol])

theorem four_lt_ball : (4 : ℝ≥0∞) < volume (ball (0 : Space 8) 1) := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 4) (by simp [Space])]
  have h4 : (4:ℝ) < π^4 / ↑(Nat.factorial 4) := by
    norm_num [Nat.factorial]
    have h := pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide : 4 ≠ 0)
    linarith
  simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)).mpr h4


#print axioms average
#print axioms four_lt_ball
end Sharpness.Packing.Frame
