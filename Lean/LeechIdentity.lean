import LeechNumber
import SpherePacking.Dim24.Uniqueness.BS81.KissingUniqueness
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.CE.GlobalRigidity

/-! The 196560-vector kissing configuration identifies the full lattice with the fixed Golay model. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
open SpherePacking.Dim24 SpherePacking.Dim24.Uniqueness
open SpherePacking.Dim24.Uniqueness.RigidityClassify
variable {L : Submodule ℤ (Space 24)}


theorem lattice_to_leech [DiscreteTopology L] [IsZLattice ℝ L]
    (hv : ZLattice.covolume L volume = 1) (he : ∀ x ∈ L, ∃ m : ℕ, ‖x‖ ^ 2 = 2*m)
    (hs : Separated 2 (L : Set (Space 24))) :
    ∃ e : Space 24 ≃ᵢ Space 24,
      e '' (L : Set (Space 24)) = (LeechLattice : Set (Space 24)) := by
  have h := BS81.kissing_configuration_unique_24_bs81 _ (shell_kissing hs) (shell_card hv he hs)
  rw [theta_two] at h
  exact CE.lattice_isometric_leech_of_contactSet_is_leech (L' := L) inferInstance hv h

theorem identifies_twenty_four : Identifies 24 :=
  rank_twenty_four (LeechLattice : Set (Space 24)) fun _ _ _ => lattice_to_leech

theorem identifies {d : ℕ} (h : d = 8 ∨ d = 24) : Identifies d := by
  rcases h with rfl|rfl
  · exact identifies_eight
  exact identifies_twenty_four


#print axioms lattice_to_leech
#print axioms identifies_twenty_four
#print axioms identifies
end Sharpness.Packing.Rigidity
