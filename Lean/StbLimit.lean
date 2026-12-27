import StbCounts
import StbShift
import StbObserve

/-! Existence, invariance and intensity of weak limits of padded finite windows. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

variable {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → Finset (Space d)}
    {L : ι → ℝ} {μ : ProbabilityMeasure (Config d r)}

theorem finite_limit [hr : Fact (0 < r)] (hL : ∀ i, 0 < L i)
    (hl : Tendsto L l atTop) (hs : ∀ i, Separated r (u i : Set (Space d)))
    (hpad : ∀ R : ℝ, ∀ᶠ i in l, ∀ y ∈ u i, ‖y‖ + R ≤ L i)
    (hd : Tendsto (fun i => ((u i).card : ℝ) / vol d (L i)) l (𝓝 D))
    (hμ : Tendsto (fun i => law (finiteView (u i) (hs i)) (hL i)) l (𝓝 μ)) :
    Stationary (μ : Measure (Config d r)) Config.pts r D := by
  apply stationary_of_counts hL hl hμ
  intro R _
  have h (n : ℕ) :
      (∫ V, observe V.pts (ramp d R n) ∂(μ : Measure (Config d r))) =
      D * ∫ x, ramp d R n x := by
    have hc := ramp_continuous d R n
    have ht := ramp_compact d R n
    refine tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
        (continuous_observe hr.out hc ht) hμ) ((hd.mul_const _).congr' ?_)
    filter_upwards [hpad R] with i hi
    exact (exact_mean hr.out (hL i) (hs i) hi hc ht (fun x => ramp_vanish n x)).symm
  exact tendsto_nhds_unique (expected_counts hr.out (μ : Measure (Config d r)) R)
    (((ramp_integral d R).const_mul D).congr' (Eventually.of_forall fun n => (h n).symm))

theorem weak_limit [Fact (0 < r)] (ν : ℕ → ProbabilityMeasure (Config d r)) :
    ∃ (μ : ProbabilityMeasure (Config d r)) (l : Filter ℕ),
      l.NeBot ∧ l ≤ atTop ∧ Tendsto ν l (𝓝 μ) := by
  let p := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨μ,_,hm⟩ := isCompact_univ.ultrafilter_le_nhds' (p.map ν) (univ_mem)
  exact ⟨μ,p,inferInstance,Ultrafilter.of_le atTop,hm⟩

#print axioms finite_limit
#print axioms weak_limit
end Sharpness.Packing.Stability
