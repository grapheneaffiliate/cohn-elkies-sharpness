import PerCharacters

/-! Recovering the coefficients of a reciprocal-lattice sum with the covolume factor. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

theorem synthesis_moves (L : Submodule ℤ (Space d))
    (c : dual L → ℂ) (j : L) (x : Space d) :
    (∑' i : dual L, c i * phase (-(i : Space d)) ((j : Space d)+x)) =
      ∑' i : dual L, c i * phase (-(i : Space d)) x := by
  refine tsum_congr fun i => ?_
  rw [phase_add_right,phase_of_integral (dual_pair ((dual L).neg_mem i.property) j.property),one_mul]

variable (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

theorem recover_frequency
    (y : dual L) (F : Set (Space d)) (hF : IsAddFundamentalDomain L F volume)
    (c : dual L → ℂ) (hc : Summable c) :
    (∫ x in F, (∑' i : dual L, c i * phase (-(i : Space d)) x) * phase y x) =
      (ZLattice.covolume L volume : ℂ) * c y := by
  have hv := (ZLattice.covolume_eq_measure_fundamentalDomain L volume hF).symm
  have hfin : volume F ≠ ⊤ := by
    intro he
    have hz : volume.real F = 0 := by rw [measureReal_def,he,ENNReal.toReal_top]
    exact (ZLattice.covolume_pos L volume).ne' (hv.symm.trans hz)
  let t (i : dual L) (x : Space d) := c i * phase (-(i : Space d) + (y : Space d)) x
  have ht : ∀ i x, ‖t i x‖ = ‖c i‖ := by
    intro i x
    simp [t,phase,Complex.norm_exp]
  have hi : ∀ i, Integrable (t i) (volume.restrict F) := by
    intro i
    have hbound : Integrable (fun _ => ‖c i‖) (volume.restrict F) := integrableOn_const hfin
    apply hbound.mono'
    · apply Continuous.aestronglyMeasurable
      unfold t phase
      fun_prop
    · exact Filter.Eventually.of_forall fun x => (ht i x).le
  have hs : Summable fun i => ∫ x in F, ‖t i x‖ := by
    simp only [ht,setIntegral_const,smul_eq_mul]
    exact hc.norm.mul_left _
  have hterms (x : Space d) :
      (∑' i : dual L, c i * phase (-(i : Space d)) x) * phase y x = ∑' i, t i x := by
    rw [← tsum_mul_right]
    exact tsum_congr fun i => by unfold t; rw [phase_add_left,mul_assoc]
  simp_rw [hterms]
  rw [← integral_tsum_of_summable_integral_norm hi hs,tsum_eq_single y]
  · simp [t,phase,hv,Complex.real_smul]
  · intro i hne
    have hw : -(i : Space d) + (y : Space d) ≠ 0 := by
      intro hz
      apply hne
      exact Subtype.ext (neg_add_eq_zero.mp hz)
    have hmem : -(i : Space d) + (y : Space d) ∈ dual L := (dual L).add_mem ((dual L).neg_mem i.property) y.property
    unfold t
    rw [integral_const_mul,integral_phase_zero L F hF hw (fun _ hy => dual_pair hmem hy),mul_zero]

#print axioms recover_frequency
end Sharpness.Packing.Periodic
