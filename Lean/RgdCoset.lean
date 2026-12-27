import RgdMissing

/-! The affine closure condition identifies all points of the canonical coset. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


/-- An actual full lattice and its translate. All of its vectors have even squared length. -/
def UnitCoset (r : ℝ) (S : Set (Space d)) : Prop :=
  ∃ (L : Submodule ℤ (Space d)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
    IntegralHull L ∧ ZLattice.covolume L volume = 1 ∧
    (∀ x ∈ L, ∃ m : ℕ, ‖x‖ ^ 2 = 2*m) ∧ Separated r (L : Set (Space d)) ∧
    ∃ z : Space d, ∀ x, x ∈ S ↔ x-z ∈ L

theorem Thick.nonempty (h : Thick r S) : S.Nonempty := by
  by_contra! he
  have hu := h.2.2
  rw [he] at hu
  simp [upper] at hu

theorem coset_eq (h : ClosedTriples S)
    (hd : differences S = (hullZ S : Set (Space d))) (hz : z ∈ S) (x : Space d) :
    x ∈ S ↔ x-z ∈ hullZ S := by
  refine ⟨fun hx => sub_mem_hullZ hx hz,fun hx => ?_⟩
  obtain ⟨u,hu,v,hv,he⟩ := (show x-z ∈ differences S from hd.symm.subset hx)
  simpa only [← he,sub_add_cancel] using h u hu v hv z hz

theorem Thick.lattice (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hs : Thick r S) (hc : ClosedTriples S) : UnitCoset r S := by
  obtain ⟨z,hz⟩ := hs.nonempty
  obtain ⟨ht,hlat,hi,hv,he,hmin⟩ := grid_structure hd hr hs.1 hs.2.2 hl hs.2.1
  refine ⟨hullZ S,ht,hlat,hi,hv,fun _ hx => hullZ_even hs.2.1 hx,?_,z,coset_eq hc he hz⟩
  intro x hx y hy hne
  rw [dist_eq_norm]
  exact hmin _ ((hullZ S).sub_mem hx hy) (sub_ne_zero.mpr hne)

theorem repeats_coset (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (hf : StrictTest r f)
    (hs : Separated r S) (hp : Repeats S) (hu : upper S = 1) : UnitCoset r S := by
  have ht : Thick r S := ⟨hs,even_repeats hd hr hf hs hp hu,by
    rw [hu,← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact grid_threshold.2⟩
  exact ht.lattice hd hr hl (no_missing fun _ =>
    (missing_charge hd hr hl (by positivity)).absent hr hs hp hu ht)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}
variable [IsProbabilityMeasure μ]

theorem Stationary.complete_ae (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hf : StrictTest r f) (ha : Stationary μ A r 1) :
    ∀ᵐ ω ∂μ, Thick r (A ω) ∧ ClosedTriples (A ω) := by
  have ht := ha.thick hd hr hl hf
  have h (n : ℕ) : ∀ᵐ ω ∂μ, ¬Missing (n+1) (A ω) :=
    (missing_charge hd hr hl (by positivity)).excluded ha ht (missing_open hr (by positivity))
  filter_upwards [ht,ae_all_iff.mpr h] with ω hω hw
  exact ⟨hω,no_missing hw⟩

theorem Supported.closed (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hf : StrictTest r f) (ha : Stationary μ A r 1) (hs : Supported μ A r S) :
    ClosedTriples S :=
  no_missing fun _ => (missing_charge hd hr hl (by positivity)).off_support ha
    (ha.thick hd hr hl hf) (missing_open hr (by positivity)) hs


#print axioms Thick.nonempty
#print axioms coset_eq
#print axioms Thick.lattice
#print axioms repeats_coset
#print axioms Stationary.complete_ae
#print axioms Supported.closed
end Sharpness.Packing.Rigidity
