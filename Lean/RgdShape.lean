import RgdModels

/-! Turn a normalized lattice coset into an exact formula for every center at the original separation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem Identifies.shape (hi : Identifies d) (hr : 0 < r)
    (hs : UnitCoset (radius d) ((radius d/r) • S)) : Shape r S := by
  obtain ⟨L,_,_,hi',hv,he,hsep,z,hz⟩ := hs
  obtain ⟨e,he'⟩ := hi L hi' hv he hsep
  refine ⟨(r/radius d) • z,e.symm,?_⟩
  have h0 := radius_pos d
  have hi1 : (r/radius d)*(radius d/r) = 1 := by field_simp
  rw [← he',Set.image_image]
  simp only [e.symm_apply_apply]
  ext x
  constructor
  · intro hx
    refine ⟨(radius d/r) • x - z,(hz _).mp ⟨x,hx,rfl⟩,?_⟩
    dsimp only
    rw [← smul_add,add_sub_cancel,smul_smul,hi1,one_smul]
  rintro ⟨w,hw,rfl⟩
  dsimp only
  rw [← smul_add]
  obtain ⟨x,hx,hx'⟩ := (hz (z+w)).mpr (by rw [add_sub_cancel_left];exact hw)
  change (radius d/r) • x = z+w at hx'
  rw [← hx',smul_smul,hi1,one_smul]
  exact hx

theorem shape_self (d : ℕ) : Shape (radius d) (model d : Set (Space d)) := by
  refine ⟨0,LinearIsometryEquiv.refl ℝ _,?_⟩
  simp [(radius_pos d).ne']

theorem example_eight :
    Separated (Real.sqrt 2) (Eight.lattice : Set (Space 8)) ∧
      PeriodLattice (Eight.lattice : Set (Space 8)) ∧ upper (Eight.lattice : Set (Space 8)) = 1 ∧
      ∃ μ : Measure (Space 8), IsProbabilityMeasure μ ∧
        VagueStationary μ (orbit (Eight.lattice : Set (Space 8))) (Real.sqrt 2) 1 ∧
        VagueSupport μ (orbit (Eight.lattice : Set (Space 8))) (Real.sqrt 2) Eight.lattice := by
  simpa only [model_eight,radius_eight] using model_witness (d := 8) (Or.inl rfl)

theorem example_twenty_four :
    let S := (Leech.normalized Leech.Golay.C : Set (Space 24))
    Separated 2 S ∧ PeriodLattice S ∧ upper S = 1 ∧
      ∃ μ : Measure (Space 24), IsProbabilityMeasure μ ∧
        VagueStationary μ (orbit S) 2 1 ∧ VagueSupport μ (orbit S) 2 S := by
  simpa only [model_twenty_four,radius_twenty_four] using
    model_witness (d := 24) (Or.inr rfl)


#print axioms Identifies.shape
#print axioms shape_self
#print axioms example_eight
#print axioms example_twenty_four
end Sharpness.Packing.Rigidity
