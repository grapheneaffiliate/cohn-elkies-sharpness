import StbWindow

/-! All weak limits of growing ball averages are translation invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

variable {ι : Type*} {l : Filter ι} [l.NeBot] {U : ι → Config d r} {L : ι → ℝ}
    {μ : ProbabilityMeasure (Config d r)}

theorem limit_shift_integral [Fact (0 < r)] (hL : ∀ i, 0 < L i)
    (hl : Tendsto L l atTop) (hμ : Tendsto (fun i => law (U i) (hL i)) l (𝓝 μ))
    (z : Space d) {F : Config d r → ℝ} (hc : Continuous F) :
    (∫ V, F (shift z V) ∂(μ : Measure (Config d r))) = ∫ V, F V ∂(μ : Measure (Config d r)) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨M,hM,hCM⟩ : ∃ M : ℝ, 0 < M ∧ C ≤ M :=
    ⟨|C|+1,by positivity,by linarith [le_abs_self C]⟩
  have hb : ∀ X, ‖F X‖ ≤ M := fun X => (hC X (Set.mem_univ _)).trans hCM
  have h₁ := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace
    (show Continuous fun V => F (shift z V) from hc.comp (shift_continuous z)) hμ
  have h₂ := ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace hc hμ
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique (h₁.sub h₂) (Metric.tendsto_nhds.mpr ?_)
  intro ε he
  filter_upwards [hl.eventually (orbit_error z hc hb hM he)] with i hi
  rw [Real.dist_eq,sub_zero]
  exact hi (hL i) (U i)

theorem limit_shift [Fact (0 < r)] (hL : ∀ i, 0 < L i)
    (hl : Tendsto L l atTop) (hμ : Tendsto (fun i => law (U i) (hL i)) l (𝓝 μ))
    (z : Space d) :
    (μ : Measure (Config d r)).map (shift z) = (μ : Measure (Config d r)) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro F
  have hf : Continuous (F : Config d r → ℝ) := map_continuous F
  rw [integral_map (shift_continuous z).measurable.aemeasurable hf.aestronglyMeasurable]
  exact limit_shift_integral hL hl hμ z hf

theorem stationary_of_counts [Fact (0 < r)] (hL : ∀ i, 0 < L i)
    (hl : Tendsto L l atTop) (hμ : Tendsto (fun i => law (U i) (hL i)) l (𝓝 μ))
    (h : ∀ R : ℝ, 0 < R →
      (∫ V, number V.pts R ∂(μ : Measure (Config d r))) = D * vol d R) :
    Stationary (μ : Measure (Config d r)) Config.pts r D := by
  refine ⟨Config.sep,h,?_⟩
  intro P hp z
  have hm := (open_local hp).measurableSet
  refine ⟨(shift_continuous z).measurable hm,?_⟩
  have hz := congrArg (fun ν : Measure (Config d r) => ν {V | P V.pts}) (limit_shift hL hl hμ z)
  exact (Measure.map_apply (shift_continuous z).measurable hm).symm.trans hz

#print axioms limit_shift_integral
#print axioms limit_shift
#print axioms stationary_of_counts
end Sharpness.Packing.Stability
