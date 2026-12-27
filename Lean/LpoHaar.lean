import Sharpness.CESmoothing
import Sharpness.CEOptimal
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Star.Unitary

/-! The orthogonal group and its probability Haar measure. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

abbrev Rot (d : ℕ) := ↥(unitary (Space d →L[ℝ] Space d))

local instance : ContinuousStar (Space d →L[ℝ] Space d) :=
  ⟨(ContinuousLinearMap.adjoint : (Space d →L[ℝ] Space d) ≃ₗᵢ⋆[ℝ] (Space d →L[ℝ] Space d)).continuous⟩

instance instTop : IsTopologicalGroup (Rot d) := by unfold Rot; infer_instance

def whole (d : ℕ) : TopologicalSpace.PositiveCompacts (Rot d) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def uniform (d : ℕ) : Measure (Rot d) := Measure.haarMeasure (whole d)

instance : IsProbabilityMeasure (uniform d) :=
  ⟨Measure.haarMeasure_self (K₀:=whole d)⟩

instance : (uniform d).IsMulLeftInvariant := by unfold uniform; infer_instance

def act (g : Rot d) : Space d ≃ₗᵢ[ℝ] Space d := Unitary.linearIsometryEquiv (g⁻¹)

#print axioms instTop
#print axioms act

end Sharpness.Packing.Extension
