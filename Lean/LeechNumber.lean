import LeechShell
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.MinShell

/-! The first possible nonzero shell of the recovered lattice has exactly 196560 points. -/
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


theorem shell_card [DiscreteTopology L] [IsZLattice ℝ L]
    (hv : ZLattice.covolume L volume = 1) (he : ∀ x ∈ L, ∃ m : ℕ, ‖x‖ ^ 2 = 2*m)
    (hs : Separated 2 (L : Set (Space 24))) :
    Set.ncard (RigidityClassify.thetaShell L 2) = 196560 :=
  NiemeierRootless.minShell_ncard_eq_196560_of_even_unimodular_rootless L he hv
    (rootless_of_separation hs)

theorem model_shell_card :
    Set.ncard {x : Space 24 | x ∈ (model 24 : Set (Space 24)) ∧ ‖x‖ = 2} = 196560 := by
  have h : 24 = 8 ∨ 24 = 24 := Or.inr rfl
  obtain ⟨_,_,hv,hs,_⟩ := model_data h
  rw [radius_twenty_four] at hs
  rw [← theta_two]
  exact shell_card hv (model_even h) hs


#print axioms shell_card
#print axioms model_shell_card
end Sharpness.Packing.Rigidity
