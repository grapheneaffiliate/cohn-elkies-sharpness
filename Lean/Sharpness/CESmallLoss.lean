import Sharpness.CEWindow
import Sharpness.CENear

/-!
# Packing equality yields large windows with small pair loss

No attainment of the packing supremum or smooth functional infimum
is needed. A single near-minimizing competitor works for all large
window thresholds at the chosen accuracy.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open MeasureTheory Filter Metric
open scoped FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ}

theorem near_test (d : ℕ) (hr : 0 < r) {η : ℝ} (hη : 0 < η) :
    ∃ f : 𝓢(Space d, ℂ), Feasible f r ∧ cost f < (1+η)*LP d r := by
  have hlt : LP d r < (1+η)*LP d r :=
    lt_mul_of_one_lt_left (lp_pos d hr) (lt_add_of_pos_right _ hη)
  obtain ⟨t,⟨f,hf,rfl⟩,ht⟩ := exists_lt_of_csInf_lt (Ratios_nonempty (Space d) hr) hlt
  exact ⟨_,hf,ht⟩

theorem loss_algebra {η V L c N A D : ℝ} (hη : 0 < η) (hu : η ≤ 1/4)
    (hv : 0 ≤ V) (hl : 0 < L) (ha : 0 < A)
    (hc : c < (1+η)*L) (hn : (1-η)*L*V < N)
    (hd : N*A + D ≤ A*(c*(1+η)*V)) :
    D < 5*η*N*A := by
  have h1 : (1+η)^2 ≤ (1+5*η)*(1-η) := by nlinarith
  have h2 : c*(1+η)*V < (1+5*η)*N := by
    calc
      _ ≤ ((1+η)*L)*(1+η)*V := by gcongr
      _ = (1+η)^2 * (L*V) := by ring
      _ ≤ ((1+5*η)*(1-η)) * (L*V) := by gcongr
      _ = (1+5*η)*((1-η)*L*V) := by ring
      _ < (1+5*η)*N := by gcongr
  linarith only [hd, mul_lt_mul_of_pos_left h2 ha]

theorem few_losses (hd : 0 < d) (hr : 0 < r)
    (h : density d r = ENNReal.ofReal (LP d r))
    (e : ∀ f : 𝓢(Space d, ℂ), Feasible f r → PositiveEnergy f)
    {η : ℝ} (hη : 0 < η) (hu : η ≤ 1/4) :
    ∃ f : 𝓢(Space d, ℂ), Feasible f r ∧ cost f < (1+η)*LP d r ∧
    ∀ T : ℝ, ∃ R : ℝ, ∃ s : Finset (Space d), T < R ∧ Separated r (s : Set (Space d)) ∧
      (∀ x ∈ s, x ∈ ball (0 : Space d) R) ∧
      (1-η)*LP d r * vol d (R+r) < s.card ∧
      defect f s < 5*η*s.card*(f 0).re := by
  obtain ⟨f,hf,hc⟩ := near_test d hr hη
  refine ⟨f,hf,hc,?_⟩
  intro T
  obtain ⟨U,hU⟩ := eventually_atTop.1 (window_estimate hd hf (e _ hf) η hη)
  obtain ⟨R,s,hR,hs,hb,hn⟩ := equality_windows d r hr h η hη (by linarith) (max T U)
  have hR' := max_lt_iff.mp hR
  refine ⟨R,s,hR'.1,hs,hb,hn,?_⟩
  exact loss_algebra hη hu ENNReal.toReal_nonneg (lp_pos d hr) hf.first_pos hc hn
    (hU R hR'.2.le s hb)

theorem prune {f : 𝓢(Space d, ℂ)} (hf : Feasible f r)
    {s : Finset (Space d)} (hs : Separated r (s : Set (Space d)))
    {δ : ℝ} (hδ : 0 < δ) (he : defect f s < δ^2*s.card*(f 0).re) :
    ∃ t : Finset (Space d), t ⊆ s ∧ (1-δ)*(s.card : ℝ) < t.card ∧
      ∀ x ∈ t, ∑ y ∈ t, loss f x y ≤ δ*(f 0).re := by
  let L (x : Space d) := ∑ y ∈ s, loss f x y
  let bad (x : Space d) := δ*(f 0).re < L x
  classical
  let b := s.filter bad
  let t := s.filter (fun x => ¬ bad x)
  have hb : (b.card:ℝ) * (δ*(f 0).re) ≤ defect f s := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, defect_eq]
    refine le_trans (b := ∑ x ∈ b, L x) (Finset.sum_le_sum ?_) ?_
    · exact fun x hx => le_of_lt (Finset.mem_filter.mp hx).2
    · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro x hx _
      exact Finset.sum_nonneg fun y hy => loss_nonneg hf hs _ _ hx hy
  have hcard : (b.card:ℝ) < δ*s.card := by
    apply (mul_lt_mul_iff_left₀ (mul_pos hδ hf.first_pos)).mp
    calc
      _ ≤ _ := hb
      _ < _ := he
      _ = _ := by ring
  have heq : (b.card:ℝ) + t.card = s.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := s) bad

  have hts : t ⊆ s := Finset.filter_subset _ _
  refine ⟨t,hts,by linarith,?_⟩
  intro x hx
  refine le_trans ?_ (le_of_not_gt (show ¬ δ*(f 0).re < L x from
    (Finset.mem_filter.mp hx).2))
  exact Finset.sum_le_sum_of_subset_of_nonneg hts
    (fun y hy _ => loss_nonneg hf hs x y (hts hx) hy)

#print axioms loss_algebra
#print axioms near_test
#print axioms few_losses
#print axioms prune
end Sharpness.Packing
