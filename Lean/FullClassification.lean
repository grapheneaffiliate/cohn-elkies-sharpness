import FullRigidity
import ExplicitClassification

/-!
# The 8-and-24 classification

No lattice, extremizer, contact configuration, test function, or modular equation
is a hypothesis of the classification. The two rigidity conclusions have their
own explicit quantifiers. The deterministic rigidity conclusion uses periodicity.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Real Pointwise
namespace Sharpness.Packing
open Rigidity

/-- The manuscript's main theorem, including both rigidity clauses. -/
theorem full_classification (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    density d r ≤ ENNReal.ofReal (LP d r) ∧
    (density d r = ENNReal.ofReal (LP d r) ↔ d = 8 ∨ d = 24) ∧
    (∀ S : Set (Space d), Separated r S → PeriodLattice S →
      upper S = ENNReal.ofReal (LP d r) → Shape r S) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Ω → Set (Space d)), VagueStationary μ A r (LP d r) →
      ∀ S : Set (Space d), VagueSupport μ A r S → Shape r S) := by
  obtain ⟨hle,heq⟩ := classification d hd r hr
  refine ⟨hle,heq,?_,?_⟩
  · intro S hs hp hu
    exact (hp.repeats.rigid hd hr hs hu).2
  intro Ω _ μ _ A ha S hs
  exact (hs.rigid hd hr ha).2

/-- Equivalent packing and Fourier optima with the explicit Mathlib-based definitions.
The ordinary sphere-packing fraction uses the upstream constant over every separation. -/
theorem full_values (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    (Audit.packingValue d r = ENNReal.ofReal (Audit.fourierValue d r) ↔ d = 8 ∨ d = 24) ∧
    (SpherePackingConstant d =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r/2)) *
        ENNReal.ofReal (Audit.fourierValue d r) ↔ d = 8 ∨ d = 24) ∧
    (density d r < ENNReal.ofReal (LP d r) ↔ d ≠ 8 ∧ d ≠ 24) := by
  refine ⟨(Audit.full_statement d hd r hr).2,?_,strict_gap_iff d hd r hr⟩
  rw [Audit.fourier_eq]
  exact (Volume.native_classification d hd r hr).2

/-- Two-sided classification of the sharp periodic sets and the possible supports
of sharp stationary laws. The equivalences include existence for every model copy. -/
theorem sharp_configurations (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) (S : Set (Space d)) :
    ((Separated r S ∧ PeriodLattice S ∧ upper S = ENNReal.ofReal (LP d r)) ↔
      (d = 8 ∨ d = 24) ∧ Shape r S) ∧
    (Volume.Realized r (LP d r) S ↔ (d = 8 ∨ d = 24) ∧ Shape r S) :=
  ⟨periodic_characterization hd hr S,stationary_characterization hd hr S⟩

/-- Explicit models certify both versions of the conclusion for every separation. -/
theorem model_witnesses (d : ℕ) (h : d = 8 ∨ d = 24) (r : ℝ) (hr : 0 < r) :
    let S := (r/radius d) • (model d : Set (Space d))
    Separated r S ∧ PeriodLattice S ∧ upper S = ENNReal.ofReal (LP d r) ∧
      Volume.Realized r (LP d r) S ∧ ∃ x ∈ S, ∃ y ∈ S, dist x y = r :=
  Volume.copies h hr (Volume.scaled_model_shape d r)

#print axioms full_classification
#print axioms full_values
#print axioms sharp_configurations
#print axioms model_witnesses
end Sharpness.Packing
