import Sharpness.CELatticeCount

/-!
# Unit upper density of a lattice of covolume one

A tile meeting the smaller ball has its center in the counting window.
The resulting lower estimate and the lattice window upper estimate give
equality without a restriction on dimension.
-/

set_option autoImplicit false
open MeasureTheory Filter Metric Module ZSpan
open scoped Pointwise Topology
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ}
variable (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

theorem lattice_window_lower (F : Set (Space d)) (hF : IsAddFundamentalDomain L F volume)
    {a : ℝ} (ha : ∀ y ∈ F, ‖y‖ ≤ a) (R : ℝ) :
    volume (ball (0 : Space d) (R-a)) ≤
      (↑((L : Set (Space d)) ∩ ball 0 R).encard : ENNReal) * volume F := by
  have : MeasurableVAdd L (Space d) :=
    (inferInstance : MeasurableVAdd L.toAddSubgroup (Space d))
  have : VAddInvariantMeasure L (Space d) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
  let B := ball (0 : Space d) (R-a)
  let S := {x : L | (x : Space d) ∈ ball (0 : Space d) R}
  let f : L → ENNReal := fun x => volume ((x +ᵥ B) ∩ F)
  have hs : Function.support f ⊆ S := by
    intro x hx
    have hne : ((x +ᵥ B) ∩ F).Nonempty := by
      apply Set.ne_empty_iff_nonempty.mp
      intro he
      exact hx (by simp [f,he])
    obtain ⟨y,hy,hyF⟩ := hne
    rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hy
    change -(x : Space d) + y ∈ ball (0 : Space d) (R-a) at hy
    rw [mem_ball,dist_zero_right,add_comm,← sub_eq_add_neg] at hy
    change (x : Space d) ∈ ball (0 : Space d) R
    rw [mem_ball,dist_zero_right]
    have hn := norm_sub_le y (y-(x : Space d))
    rw [sub_sub_cancel] at hn
    linarith only [ha y hyF,hy,hn]
  have he : S.encard ≤ ((L : Set (Space d)) ∩ ball 0 R).encard :=
    Set.encard_le_encard_of_injOn (f := fun x : L => (x : Space d))
      (fun x hx => ⟨x.property,hx⟩) Subtype.val_injective.injOn
  calc
    _ = ∑' x : L, f x := hF.measure_eq_tsum B
    _ = ∑' x : S, f x := (tsum_subtype_eq_of_support_subset hs).symm
    _ ≤ ∑' _x : S, volume F :=
      tsum_le_tsum fun _ => measure_mono Set.inter_subset_right
    _ = (S.encard : ENNReal) * volume F := ENNReal.tsum_set_const _ _
    _ ≤ _ := mul_le_mul_left (ENat.toENNReal_mono he) _

theorem lattice_upper_one (hvol : ZLattice.covolume L volume = 1) :
    upper (L : Set (Space d)) = 1 := by
  apply le_antisymm
  · have hu := upper_le_inv_covolume L (S := (L : Set (Space d))) 0
      (fun _ hx => by rw [sub_zero]; exact hx)
    simpa [hvol] using hu
  let b := Module.Free.chooseBasis ℤ L
  let F := fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain b volume
  obtain ⟨a,ha⟩ := isBounded_iff_forall_norm_le.mp
    (show Bornology.IsBounded F from fundamentalDomain_isBounded _)
  have hv : volume F = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF] at hvol
    exact (ENNReal.toReal_eq_one_iff _).mp hvol
  have ht : Tendsto (fun R : ℝ => (1-a/R)^d) atTop (𝓝 1) := by
    have hzero : Tendsto (fun R : ℝ => a/R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).pow d
  unfold upper
  have he := (ENNReal.tendsto_ofReal ht).limsup_eq
  rw [ENNReal.ofReal_one] at he
  rw [← he]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_gt_atTop a] with R hR hRa
  have hp := (measure_ball_pos volume (0 : Space d) hR).ne'
  have hmul : (1-a/R)*R = R-a := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne']
  have hpos : 0 < 1-a/R := sub_pos.mpr ((div_lt_one hR).mpr hRa)
  have lower := lattice_window_lower L F hF ha R
  rw [hv,mul_one,← hmul,Measure.addHaar_ball_mul_of_pos volume _ hpos,
    show finrank ℝ (Space d) = d by simp [Space]] at lower
  conv_rhs => rw [div_eq_mul_inv,mul_comm]
  rw [← ENNReal.mul_le_iff_le_inv hp measure_ball_lt_top.ne, mul_comm (volume (ball (0 : Space d) R))]
  exact lower

#print axioms lattice_window_lower
#print axioms lattice_upper_one

end Sharpness.Packing
