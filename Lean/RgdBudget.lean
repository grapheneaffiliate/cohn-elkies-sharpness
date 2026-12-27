import RgdLocal
import RgdNet

/-! A local defect with a positive cost per disjoint occurrence cannot recur on a positive fraction of a sharp packing. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


/-- A local event P with disjoint occurrence cost c in every sample satisfying G. -/
def Charged (G P : Set (Space d) → Prop) : Prop :=
  ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
    ∀ X : Set (Space d), G X → ∀ t : Finset (Space d), Separated a (t : Set (Space d)) →
      (∀ z ∈ t, ‖z‖ < R/2) → (∀ z ∈ t, P (viewed z X)) →
      number X R + c * t.card ≤ (1+ε) * vol d R

/-- Relatively dense translational periods suffice for deterministic recurrence. -/
def Repeats (S : Set (Space d)) : Prop := DenseOrigins {z | viewed z S = S}

/-- The usual full-rank period lattice is a special case. -/
def PeriodLattice (S : Set (Space d)) : Prop :=
  ∃ L : Submodule ℤ (Space d), ∃ _ : DiscreteTopology L, ∃ _ : IsZLattice ℝ L,
    ∀ z ∈ L, ∀ x, x ∈ S ↔ x+z ∈ S

theorem PeriodLattice.repeats (h : PeriodLattice S) : Repeats S := by
  obtain ⟨L,_,_,hL⟩ := h
  obtain ⟨M,hM,h⟩ := lattice_dense L
  refine ⟨M,hM,fun x => ?_⟩
  obtain ⟨z,hz,he⟩ := h x
  refine ⟨z,?_,he⟩
  ext y
  exact (hL z hz y).symm

variable {G P : Set (Space d) → Prop}

theorem frequent_number (hr : 0 < r) (hs : Separated r S) (hu : upper S = 1)
    (ha : 0 < a) (ha' : a < 1) : ∃ᶠ R : ℝ in atTop, a * vol d R < number S R := by
  by_contra h
  have hh : ∀ᶠ R : ℝ in atTop, number S R ≤ a * vol d R := by
    simpa [not_frequently] using h
  have hl : upper S ≤ ENNReal.ofReal a := by
    apply window_limit d 1 one_pos S a ha
    intro ε hε
    filter_upwards [hh] with R hR
    intro s ht
    have hv : 0 ≤ vol d R := ENNReal.toReal_nonneg
    exact ((count_lower hr hs ht).trans hR).trans (mul_le_mul
      (le_mul_of_one_le_right ha.le (by linarith : 1 ≤ 1+ε))
      (vol_mono _ (by linarith)) hv (by positivity))
  rw [hu,← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff ha.le] at hl
  exact ha'.not_ge hl

theorem Charged.absent (h : Charged G P) (hr : 0 < r) (hs : Separated r S)
    (hp : Repeats S) (hu : upper S = 1) (hg : G S) : ¬P S := by
  intro he
  obtain ⟨a,c,ha,hc,hh⟩ := h
  obtain ⟨b,hb,hn⟩ := net hp ha
  let ε := min (c*b/3) (1/2)
  have hε : 0 < ε := by unfold ε; positivity
  have he' : 2*ε < c*b := by
    have := min_le_left (c*b/3) (1/2:ℝ)
    unfold ε; linarith [mul_pos hc hb]
  have h1 : 0 < 1-ε := by unfold ε; linarith [min_le_right (c*b/3) (1/2:ℝ)]
  obtain ⟨R,hR,hnet,hbound,hpos⟩ := ((frequent_number hr hs hu h1 (by linarith)).and_eventually
    (hn.and ((hh ε hε).and (eventually_gt_atTop (0:ℝ))))).exists
  obtain ⟨t,ht,hb',hsub,hn'⟩ := hnet
  have hbnd := hbound S hg t ht hb' (fun z hz => by
    rw [show viewed z S = S from hsub z hz];exact he)
  linarith [mul_le_mul_of_nonneg_left hn' hc.le,mul_lt_mul_of_pos_right he' (volume_pos d hpos)]


#print axioms PeriodLattice.repeats
#print axioms frequent_number
#print axioms Charged.absent
end Sharpness.Packing.Rigidity
