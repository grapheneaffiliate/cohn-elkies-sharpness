import StbDensity
import FullClassification

/-! Concrete models realize the density hypotheses at arbitrarily large radii. Zero tolerance would invalidate the result. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem finite_witness (h : d = 8 ∨ d = 24) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ᶠ R : ℝ in atTop, ∃ s : Finset (Space d),
      s.Nonempty ∧ Separated r (s : Set (Space d)) ∧ (∀ x ∈ s, x ∈ ball 0 R) ∧
      (LP d r-δ)*vol d R < s.card ∧
      (s : Set (Space d)) = ((r/radius d) • (model d : Set (Space d))) ∩ ball 0 R := by
  obtain ⟨hs,_,hu,_⟩ := model_witnesses d h r hr
  have hp := lp_pos d hr
  have hb := max_lt (sub_lt_self (LP d r) hδ) hp
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  obtain ⟨hlo,hpos⟩ := max_lt_iff.mp ha
  apply ((frequent_dense hr hs hu hpos ha').and_eventually
    (eventually_gt_atTop (0:ℝ))).mono
  rintro R ⟨hR,hr'⟩
  obtain ⟨s,he,hn⟩ := count_finite hr hs R
  have hv := volume_pos d hr'
  have hcnt := hR.trans_eq hn.symm
  have hnon : (0:ℝ) < s.card := (mul_pos hpos hv).trans hcnt
  exact ⟨s, Finset.card_pos.mp (by exact_mod_cast hnon),
    (fun _ hx _ hy hxy => hs (he.subset hx).1 (he.subset hy).1 hxy),
    fun _ hx => (he.subset hx).2,
    (mul_lt_mul_of_pos_right hlo hv).trans hcnt,he⟩

theorem no_zero_tolerance (hx : x ∈ S) (hT : 0 < T) : ¬ Fits r T 0 (viewed x S) := by
  rintro ⟨_,Y,_,hc⟩
  obtain ⟨y,_,hy⟩ := hc.2 0 (by simpa [mem_viewed] using hx) (by simpa using hT)
  exact (dist_nonneg : 0 ≤ dist (0 : Space d) y).not_gt hy

theorem strict_tolerance_needed (h : d = 8 ∨ d = 24) (hr : 0 < r) (hT : 0 < T) :
    ¬ (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d),
      Separated r (s : Set (Space d)) → (∀ x ∈ s, x ∈ ball 0 R) →
      (LP d r-δ)*vol d R ≤ s.card → ∃ x ∈ s, Fits r T 0 (viewed x (s : Set (Space d)))) := by
  rintro ⟨δ,hδ,hbad⟩
  obtain ⟨R,⟨s,_,hs,hb,hc,_⟩,hm⟩ :=
    ((finite_witness h hr hδ).and_eventually hbad).exists
  obtain ⟨x,hx,hf⟩ := hm s hs hb hc.le
  exact no_zero_tolerance hx hT hf

#print axioms finite_witness
#print axioms no_zero_tolerance
#print axioms strict_tolerance_needed
end Sharpness.Packing.Stability
