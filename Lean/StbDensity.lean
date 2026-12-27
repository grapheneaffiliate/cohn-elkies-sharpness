import StbFinite
import StbTransfer

/-! Local stability for infinite packings, including nonperiodic sharp deterministic sets. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

/-- The count is in the original configuration. Matching is also tested
in the original configuration, with no artificial boundary at R. -/
theorem local_stability (hd : 3 ≤ d) (hr : 0 < r) (hT : 0 < T)
    (he : 0 < ε) (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ a < LP d r ∧ ∀ᶠ R : ℝ in atTop,
      ∀ S : Set (Space d), Separated r S → a * vol d R < number S R →
      ∀ t : Finset (Space d), (t : Set (Space d)) ⊆ S ∩ ball 0 R →
      (∀ x ∈ t, ¬ Fits r T ε (viewed x S)) → (t.card:ℝ) < c * number S R := by
  obtain ⟨δ,hδ,h⟩ := finite_stability hd hr T he (show 0 < c/8 by positivity)
  obtain ⟨a,ha,ha',hp⟩ := count_sandwich (d:=d) (by omega) hr hT hδ
  refine ⟨a,ha,ha',?_⟩
  filter_upwards [hp, (tendsto_atTop_add_const_right _ T
    (tendsto_id (α:=ℝ))).eventually h] with R h₁ h₂
  intro X hs hn t ht hbad
  obtain ⟨s,he',hn'⟩ := count_finite hr hs (R+T)
  obtain ⟨hlo,hhi⟩ := h₁ X hs hn
  have hsub : t ⊆ s := by
    intro x hx
    obtain ⟨hX,hR⟩ := ht hx
    exact he'.symm.subset ⟨hX,ball_subset_ball (by linarith) hR⟩
  have hsep : Separated r (s : Set (Space d)) := fun _ hx _ hy hne =>
    hs (he'.subset hx).1 (he'.subset hy).1 hne
  have hcnt := h₂ s hsep (fun _ hx => (he'.subset hx).2) (hlo.trans_eq hn'.symm) t hsub
    (fun _ hx hf => hbad _ hx (fits_transfer he' (ht hx).2 hf))
  rw [hn'] at hcnt
  exact hcnt.trans_le (by nlinarith)

/-- Every deterministic equality packing has arbitrarily accurate lattice windows. -/
theorem in_every_maximizer (hd : 3 ≤ d) (hr : 0 < r)
    (hs : Separated r S) (hu : upper S = ENNReal.ofReal (LP d r))
    (hT : 0 < T) (he : 0 < ε) :
    ∃ x ∈ S, Fits r T ε (viewed x S) := by
  obtain ⟨a,ha,ha',hh⟩ := local_stability hd hr hT he one_pos
  obtain ⟨R,hR,h⟩ := ((frequent_dense hr hs hu ha ha').and_eventually hh).exists
  obtain ⟨s,h₁,h₂⟩ := count_finite hr hs R
  by_contra! hn
  have hb := h S hs hR s h₁.subset (fun _ hx => hn _ (h₁.subset hx).1)
  rw [one_mul,h₂] at hb
  exact lt_irrefl _ hb

/-- This remains true off any bounded part of the packing. -/
theorem arbitrarily_far (hd : 3 ≤ d) (hr : 0 < r)
    (hs : Separated r S) (hu : upper S = ENNReal.ofReal (LP d r))
    (hT : 0 < T) (he : 0 < ε) (B : ℝ) :
    ∃ x ∈ S, B < ‖x‖ ∧ Fits r T ε (viewed x S) := by
  obtain ⟨a,ha,ha',hh⟩ := local_stability hd hr hT he (show 0 < (1:ℝ)/2 by norm_num)
  obtain ⟨t,ht,ht'⟩ := count_finite hr hs (B+1)
  have hg : ∀ᶠ R : ℝ in atTop, 2 * number S (B+1) < a * vol d R := by
    filter_upwards [(volume_ball_top (d:=d) (by omega)).eventually
      (lt_mem_nhds (show ENNReal.ofReal ((2 * number S (B+1))/a) < ⊤ from ENNReal.ofReal_lt_top))] with R hv
    rw [mul_comm a, ← div_lt_iff₀ ha]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (div_nonneg (mul_nonneg (by norm_num)
      (nonneg_number _ _)) ha.le) measure_ball_lt_top.ne).mp hv
  obtain ⟨R,hR,h,h₀⟩ := ((frequent_dense hr hs hu ha ha').and_eventually (hh.and hg)).exists
  obtain ⟨s,h₁,h₂⟩ := count_finite hr hs R
  classical
  by_contra! hn
  have hb := h S hs hR (s \ t) (fun _ hx => h₁.subset (Finset.mem_sdiff.mp hx).1)
    (fun x hx => by
      obtain ⟨hxs,hxt⟩ := Finset.mem_sdiff.mp hx
      have hxS := (h₁.subset hxs).1
      apply hn x hxS
      by_contra! hh'
      exact hxt (ht.symm.subset ⟨hxS,by rw [mem_ball,dist_zero_right]; linarith⟩))
  have hsum : (s.card:ℝ) ≤ (s \ t).card + (t.card:ℝ) := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card (s:=s) (t:=t)
  linarith

#print axioms local_stability
#print axioms in_every_maximizer
#print axioms arbitrarily_far
end Sharpness.Packing.Stability
