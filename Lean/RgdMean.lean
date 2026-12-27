import RgdOrbit

/-! Unfold the expected number of lattice centers to ordinary volume, with the counting multiplicities made explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}

variable {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
variable {F : Set (Space d)} {P : Set (Space d) → Prop}

def orbitWeight (R : ℝ) (v : L) (x : Space d) : ℝ≥0∞ :=
  (ball (0 : Space d) R).indicator (fun _ => 1) (v.val+x)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem weight_measurable (R : ℝ) (v : L) : Measurable (orbitWeight R v) :=
  (measurable_const.indicator measurableSet_ball).comp (measurable_const.add measurable_id)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem orbit_sum (hr : 0 < r) (hs : Separated r (L : Set (Space d))) (x : Space d) (R : ℝ) :
    ENNReal.ofReal (number (orbit (L : Set (Space d)) x) R) =
    ∑' v : L, orbitWeight R v x := by
  classical
  let p (v : L) := v.val + x
  let W := p ⁻¹' ball (0 : Space d) R
  have hi : Function.Injective p := fun _ _ h => Subtype.ext (add_right_cancel h)
  have he : p '' W = orbit (L : Set (Space d)) x ∩ ball 0 R := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨mem_orbit.mpr (by rw [show p v = v.val+x from rfl,add_sub_cancel_right];exact v.property),hv⟩
    rintro ⟨hy,hb⟩
    let v : L := ⟨y-x,mem_orbit.mp hy⟩
    have hp : p v = y := sub_add_cancel y x
    exact ⟨v,show p v ∈ ball 0 R by rwa [hp],hp⟩
  have hf : W.Finite := Set.Finite.of_finite_image (f := p) (by
    rw [he]
    exact separated_locally_finite hr (viewed_sep hs (-x)) isBounded_ball) hi.injOn
  rw [tsum_eq_sum (s := hf.toFinset) _]
  · unfold number
    rw [← he,Set.ncard_image_of_injective _ hi,Set.ncard_eq_toFinset_card W hf]
    have hw : (∑ v ∈ hf.toFinset, orbitWeight R v x) = ∑ _ ∈ hf.toFinset, (1:ℝ≥0∞) := by
      apply sum_congr rfl
      intro v hv
      exact Set.indicator_of_mem (show v.val+x ∈ ball (0 : Space d) R from
        hf.mem_toFinset.mp hv) _
    rw [hw]
    simp
  intro v hv
  exact Set.indicator_of_notMem (show v.val+x ∉ ball (0 : Space d) R from
    fun h => hv (hf.mem_toFinset.mpr h)) _

theorem orbit_intensity (hF : IsAddFundamentalDomain L F volume)
    (hr : 0 < r) (hs : Separated r (L : Set (Space d))) (R : ℝ) :
    (∫ x in F, number (orbit (L : Set (Space d)) x) R) = vol d R := by
  have : MeasurableVAdd L (Space d) :=
    (inferInstance : MeasurableVAdd L.toAddSubgroup (Space d))
  have : VAddInvariantMeasure L (Space d) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
  have hm : Measurable (fun x => number (orbit (L : Set (Space d)) x) R) := by
    have ha : Measurable (fun x => ∑' v : L, orbitWeight R v x) :=
      by
        simp_rw [tsum_eq_iSup_sum]
        exact Measurable.iSup fun s : Finset L => Finset.measurable_sum _ fun v _ => weight_measurable R v
    have hb := ha.ennreal_toReal
    simp_rw [← orbit_sum hr hs,ENNReal.toReal_ofReal (nonneg_number _ _)] at hb
    exact hb
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => nonneg_number _ _)
    hm.aestronglyMeasurable]
  unfold vol
  simp_rw [orbit_sum hr hs]
  rw [lintegral_tsum (fun v => (weight_measurable R v).aemeasurable)]
  have h := hF.lintegral_eq_tsum'' ((ball (0 : Space d) R).indicator
    (fun _ => (1:ℝ≥0∞)))
  rw [lintegral_indicator measurableSet_ball,setLIntegral_one] at h
  exact congrArg ENNReal.toReal h.symm


#print axioms weight_measurable
#print axioms orbit_sum
#print axioms orbit_intensity
end Sharpness.Packing.Rigidity
