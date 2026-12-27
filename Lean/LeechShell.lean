import RgdIso
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.CE.Defs
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.EvenUnimodular.ThetaSeries
import SpherePacking.Dim24.Uniqueness.LatticeInvariants

/-! Relate the normalized 24-dimensional lattice to the exact shell and kissing configuration used by the upstream rigidity theorems. -/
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


theorem rootless_of_separation (hs : Separated 2 (L : Set (Space 24))) : Rootless L := by
  intro x hx hne
  have ht : 2 ≤ ‖x‖ := by simpa using hs hx L.zero_mem hne
  nlinarith

theorem theta_two (L : Submodule ℤ (Space 24)) :
    RigidityClassify.thetaShell L 2 = {x : Space 24 | x ∈ (L : Set (Space 24)) ∧ ‖x‖ = 2} := by
  ext x
  change (x ∈ L ∧ ‖x‖^2 = 2 * ((2:ℕ):ℝ)) ↔ (x ∈ L ∧ ‖x‖ = 2)
  rw [Nat.cast_ofNat]
  exact and_congr_right fun _ =>
    ⟨fun h => by nlinarith [norm_nonneg x],fun h => by rw [h];norm_num⟩

theorem shell_kissing [DiscreteTopology L] (hs : Separated 2 (L : Set (Space 24))) :
    CE.IsKissingConfiguration (RigidityClassify.thetaShell L 2) := by
  refine ⟨Set.finite_coe_iff.mpr (RigidityClassify.finite_thetaShell L 2),?_⟩
  rw [theta_two]
  refine ⟨fun x hx => hx.2,fun {x y} hx hy hn => ?_⟩
  exact (dist_eq_norm x y) ▸ hs hx.1 hy.1 hn


#print axioms rootless_of_separation
#print axioms theta_two
#print axioms shell_kissing
end Sharpness.Packing.Rigidity
