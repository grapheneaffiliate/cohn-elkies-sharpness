import RgdTopology

/-! A random translation of a lattice. Open events are measurable, invariant in law and give positive mass at every orbit point. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


def orbit (S : Set (Space d)) (z : Space d) := viewed (-z) S

theorem mem_orbit : x ∈ orbit S z ↔ x-z ∈ S := Iff.rfl

theorem orbit_zero (S : Set (Space d)) : orbit S 0 = S := by
  rw [orbit,neg_zero,viewed_zero]

theorem orbit_view (S : Set (Space d)) (x z : Space d) :
    viewed z (orbit S x) = orbit S (x + -z) := by
  ext y
  rw [mem_viewed,mem_orbit,mem_orbit]
  rw [show y+z-x = y-(x + -z) by abel]

theorem orbit_hits (S : Set (Space d)) (R : ℝ) (h : dist x y < ε) :
    Hits R ε (orbit S x) (orbit S y) := by
  intro u hu _
  refine ⟨u-x+y,mem_orbit.mpr (by rw [add_sub_cancel_right];exact mem_orbit.mp hu),?_⟩
  rw [dist_eq_norm,show u-(u-x+y) = x-y by abel]
  rwa [dist_eq_norm] at h

theorem orbit_open (hs : Separated r S) {P : Set (Space d) → Prop} (ho : LocalOpen r P) :
    IsOpen {x | P (orbit S x)} := by
  rw [isOpen_iff]
  intro x hx
  obtain ⟨R,ε,_,he,h⟩ := ho _ (viewed_sep hs (-x)) hx
  refine ⟨ε,he,fun y hy => h (orbit S y) (viewed_sep hs (-y)) ?_⟩
  exact ⟨orbit_hits _ _ (by rw [dist_comm];exact hy),orbit_hits _ _ hy⟩

variable {L : Submodule ℤ (Space d)} [DiscreteTopology L] [IsZLattice ℝ L]
variable {F : Set (Space d)} {P : Set (Space d) → Prop}

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem orbit_period (g : L) (x : Space d) :
    orbit (L : Set (Space d)) (g +ᵥ x) = orbit (L : Set (Space d)) x := by
  ext y
  rw [mem_orbit,mem_orbit]
  change y-(g.val+x) ∈ L ↔ y-x ∈ L
  rw [add_comm,← sub_sub]
  exact ⟨fun h => (sub_add_cancel (y-x) g.val) ▸ L.add_mem h g.property,
    fun h => L.sub_mem h g.property⟩

theorem lattice_periodic (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L] :
    PeriodLattice (L : Set (Space d)) := by
  refine ⟨L,inferInstance,inferInstance,fun z hz x => ⟨fun hx => L.add_mem hx hz,fun h => ?_⟩⟩
  change x ∈ L
  simpa only [add_sub_cancel_right] using L.sub_mem (show x+z ∈ L from h) hz

theorem orbit_invariant (hF : IsAddFundamentalDomain L F volume)
    (hs : Separated r (L : Set (Space d))) (ho : LocalOpen r P) (z : Space d) :
    MeasurableSet {ω | P (viewed z (orbit (L : Set (Space d)) ω))} ∧
    volume.restrict F {ω | P (viewed z (orbit (L : Set (Space d)) ω))} =
    volume.restrict F {ω | P (orbit (L : Set (Space d)) ω)} := by
  let B := {x | P (orbit (L : Set (Space d)) x)}
  have hm : MeasurableSet B := (orbit_open hs ho).measurableSet
  let t := fun x : Space d => x + -z
  have ht : MeasurableSet (t ⁻¹' B) := hm.preimage (measurable_id.add_const _)
  have he : {ω | P (viewed z (orbit (L : Set (Space d)) ω))} = t ⁻¹' B := by
    ext x
    simp only [Set.mem_ofPred_eq,orbit_view,B,Set.mem_preimage,t]
  rw [he]
  refine ⟨ht,?_⟩
  change volume.restrict F (t ⁻¹' B) = volume.restrict F B
  rw [Measure.restrict_apply ht,Measure.restrict_apply hm]
  have hG : IsAddFundamentalDomain L ((fun x => x+z) ⁻¹' F) volume :=
    hF.preimage_of_equiv (measurePreserving_add_right volume z).quasiMeasurePreserving
      Function.bijective_id (fun g x => add_assoc g.val x z)
  have : MeasurableVAdd L (Space d) :=
    (inferInstance : MeasurableVAdd L.toAddSubgroup (Space d))
  have : VAddInvariantMeasure L (Space d) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
  have hinv (g : L) : (fun x => g +ᵥ x) ⁻¹' B = B := by
    ext x
    simp only [Set.mem_preimage,B,Set.mem_ofPred_eq,orbit_period]
  rw [hF.measure_set_eq hG hm hinv,← measure_preimage_add_right volume (-z) (B ∩ _)]
  apply congrArg volume
  ext x
  simp [t]


#print axioms mem_orbit
#print axioms orbit_zero
#print axioms orbit_view
#print axioms orbit_hits
#print axioms orbit_open
#print axioms orbit_period
#print axioms lattice_periodic
#print axioms orbit_invariant
end Sharpness.Packing.Rigidity
