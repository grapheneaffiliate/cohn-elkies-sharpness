import RgdBudget
import RgdIntensity

/-! Translation invariance turns a positive occurrence cost into an exact null-event statement. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}
variable [IsProbabilityMeasure μ]

variable {G P : Set (Space d) → Prop}

theorem Stationary.occurrence_mean (ha : Stationary μ A r D)
    (ho : LocalOpen r P) (t : Finset (Space d)) :
    ∃ f : Ω → ℝ, Integrable f μ ∧
      (∫ ω, f ω ∂μ) = (t.card : ℝ) * μ.real {ω | P (A ω)} ∧
      ∀ ω, ∃ s ⊆ t, (∀ z ∈ s, P (viewed z (A ω))) ∧ f ω = (s.card : ℝ) := by
  classical
  let B (z) := {ω | P (viewed z (A ω))}
  let g (z) := (B z).indicator (fun _ => (1:ℝ))
  have hmi (z) : Integrable (g z) μ := (integrable_const _).indicator (ha.invariant P ho z).1
  refine ⟨fun ω => ∑ z ∈ t, g z ω,integrable_finsetSum _ (fun z _ => hmi z),?_,?_⟩
  · rw [integral_finsetSum t (fun z _ => hmi z)]
    have h (z) : (∫ ω, g z ω ∂μ) = μ.real {ω | P (A ω)} := by
      unfold g B
      rw [integral_indicator_const _ (ha.invariant P ho z).1,smul_eq_mul,mul_one,
        measureReal_def,measureReal_def,(ha.invariant P ho z).2]
    simp only [h,sum_const,nsmul_eq_mul]
  · intro ω
    refine ⟨t.filter (fun z => ω ∈ B z),filter_subset _ _,fun _ hx => (mem_filter.mp hx).2,?_⟩
    simp [g,Set.indicator]

theorem Charged.null (h : Charged G P) (ha : Stationary μ A r 1)
    (hg : ∀ᵐ ω ∂μ, G (A ω)) (ho : LocalOpen r P) : μ {ω | P (A ω)} = 0 := by
  by_contra hne
  let p := μ.real {ω | P (A ω)}
  have hp : 0 < p := ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨a,c,ha',hc,hh⟩ := h
  obtain ⟨b,hb,hn⟩ := net (all_dense d) ha'
  let ε := c*b*p/2
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨R,hnet,hbound,hpos⟩ := (hn.and ((hh ε hε).and (eventually_gt_atTop (0:ℝ)))).exists
  obtain ⟨t,ht,hb',_,hn'⟩ := hnet
  obtain ⟨g,hg',hi,hj⟩ := ha.occurrence_mean ho t
  let F (ω) := number (A ω) R + c * g ω
  have hF : Integrable F μ := (ha.integrable one_pos hpos).add (hg'.const_mul c)
  have hle : F ≤ᵐ[μ] fun _ => (1+ε)*vol d R := by
    filter_upwards [hg] with ω hω
    obtain ⟨s,hs,hs',hs''⟩ := hj ω
    unfold F
    rw [hs'']
    exact hbound (A ω) hω s (fun _ hx _ hy hxy => ht (hs hx) (hs hy) hxy)
      (fun z hz => hb' _ (hs hz)) hs'
  have hI := integral_mono_ae hF (integrable_const _) hle
  unfold F at hI
  rw [integral_add (ha.integrable one_pos hpos) (hg'.const_mul c),
    integral_const_mul,hi,ha.intensity _ hpos,integral_const,probReal_univ,one_smul] at hI
  have he := mul_le_mul_of_nonneg_left hn' (mul_pos hc hp).le
  rw [one_mul] at hI
  change vol d R + c * (t.card * p) ≤ (1+ε)*vol d R at hI
  have hv := mul_pos hε (volume_pos d hpos)
  unfold ε at hI hv
  linarith

theorem Charged.excluded (h : Charged G P) (ha : Stationary μ A r 1)
    (hg : ∀ᵐ ω ∂μ, G (A ω)) (ho : LocalOpen r P) : ∀ᵐ ω ∂μ, ¬P (A ω) := by
  simpa only [ae_iff,not_not] using h.null ha hg ho

theorem Charged.off_support (h : Charged G P) (ha : Stationary μ A r 1)
    (hg : ∀ᵐ ω ∂μ, G (A ω)) (ho : LocalOpen r P) (hs : Supported μ A r S) : ¬P S :=
  fun hp => (hs.positive ha ho hp).ne (h.null ha hg ho).symm


#print axioms Stationary.occurrence_mean
#print axioms Charged.null
#print axioms Charged.excluded
#print axioms Charged.off_support
end Sharpness.Packing.Rigidity
