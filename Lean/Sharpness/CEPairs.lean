import Sharpness.CETight
import Sharpness.CEContact

/-!
# Positive proportions of near contacts in tight finite windows

Uniform count bounds at a larger separation apply to the isolated
centers in each window. No attaining infinite packing is assumed.
-/

set_option autoImplicit false
open MeasureTheory Filter Metric
open scoped FourierTransform SchwartzMap Topology
namespace Sharpness.Packing
open HalfMass

variable {d : ℕ} {r t c : ℝ}

theorem finite_window_bound (hd : 0 < d) (hr : 0 < r) (hc : LP d r < c) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d), Separated r (s : Set (Space d)) →
      (∀ x ∈ s, x ∈ ball (0 : Space d) R) → (s.card : ℝ) ≤ c * vol d R := by
  obtain ⟨_,⟨f,hf,rfl⟩,hl⟩ := exists_lt_of_csInf_lt (Ratios_nonempty (Space d) hr) hc
  change cost f < c at hl
  let ε := (c - cost f) / cost f / 2
  have hp := cost_pos hf
  have hε : 0 < ε := by unfold ε; have := sub_pos.mpr hl; positivity
  have he : cost f * (1+ε) < c := by
    unfold ε
    field_simp
    linarith
  have hlim : Tendsto (fun R : ℝ => cost f * (1+ε) * (1+r/R)^d) atTop
      (𝓝 (cost f * (1+ε))) := by
    have hzero : Tendsto (fun R : ℝ => r/R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := cost f*(1+ε))).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add hzero).pow d)
  filter_upwards [eventually_gt_atTop (0:ℝ), hlim.eventually (gt_mem_nhds he),
    window_estimate hd hf (positive_energy hf) ε hε] with R hR hlt hwin
  intro s hs hb
  have h : (s.card:ℝ) ≤ cost f * (1+ε) * vol d (R+r) := by
    apply (mul_le_mul_iff_right₀ hf.first_pos).mp
    rw [mul_comm (f 0).re]
    exact (le_add_of_nonneg_right (off_diagonal hf hs)).trans (hwin s hb)
  unfold vol at *
  rw [window_factor d hr hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_of_lt hlt) ENNReal.toReal_nonneg)

#print axioms finite_window_bound

variable {p δ : ℝ}

/-- Every set of vertices meeting all edges shorter than t has positive
relative size whenever p is positive and the count exceeds c times volume. -/
theorem finite_cover_fraction (hd : 0 < d) (ht : 0 < t) (hp : p < 1)
    (hc : LP d t < (1-p)*c) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d), (∀ x ∈ s, x ∈ ball (0 : Space d) R) →
      c * vol d R < s.card → ∀ u : Finset (Space d), u ⊆ s →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y < t → x ∈ u ∨ y ∈ u) →
      p * s.card < u.card := by
  classical
  filter_upwards [finite_window_bound hd ht hc] with R hR
  intro s hb hs u hu hcover
  have hsep : Separated t (↑(s \ u) : Set (Space d)) := by
    intro x hx y hy hne
    obtain ⟨hxs,hxu⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hys,hyu⟩ := Finset.mem_sdiff.mp hy
    exact le_of_not_gt fun h => (hcover x hxs y hys hne h).elim hxu hyu
  have hcard := hR _ hsep fun x hx => hb x (Finset.mem_sdiff.mp hx).1
  have heq : ((s \ u).card:ℝ) + u.card = s.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hu
  linarith only [hcard, heq, mul_lt_mul_of_pos_left hs (sub_pos.mpr hp)]

theorem finite_near_fraction (hd : 0 < d) (ht : 0 < t) (hp : p < 1)
    (hc : LP d t < (1-p)*c) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d), (∀ x ∈ s, x ∈ ball (0 : Space d) R) →
      c * vol d R < s.card → ∃ u : Finset (Space d), u ⊆ s ∧ p * s.card < u.card ∧
        ∀ x ∈ u, ∃ y ∈ s, x ≠ y ∧ dist x y < t := by
  classical
  filter_upwards [finite_cover_fraction hd ht hp hc] with R hR
  intro s hb hs
  let u := s.filter fun x => ∃ y ∈ s, x ≠ y ∧ dist x y < t
  have hu : u ⊆ s := Finset.filter_subset _ _
  refine ⟨u,hu,hR s hb hs u hu ?_,fun _ hx => (Finset.mem_filter.mp hx).2⟩
  exact fun _ hx y hy hne hl => Or.inl (Finset.mem_filter.mpr ⟨hx,y,hy,hne,hl⟩)

theorem vol_mono (d : ℕ) {R S : ℝ} (h : R ≤ S) : vol d R ≤ vol d S :=
  ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball h))

theorem fraction_parameters (hr : 0 < r) (ht : r < t)
    (hp : p < 1 - (r/t)^d) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧ LP d t < (1-p)*((1-η)^2*LP d r) := by
  have hl : LP d t < (1-p)*LP d r := by
    rw [lp_scale d r t hr (hr.trans ht)]
    exact mul_lt_mul_of_pos_right (by linarith) (lp_pos d hr)
  have hlim : Tendsto (fun η : ℝ => (1-p)*((1-η)^2*LP d r)) (𝓝[>] 0)
      (𝓝 ((1-p)*LP d r)) := by
    have h : ContinuousWithinAt (fun η : ℝ => (1-p)*((1-η)^2*LP d r)) (Set.Ioi 0) 0 :=
      (by fun_prop : Continuous (fun η : ℝ => (1-p)*((1-η)^2*LP d r))).continuousWithinAt
    simpa using h.tendsto
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η < δ ∧ LP d t < (1-p)*((1-η)^2*LP d r) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
      hlim.eventually (lt_mem_nhds hl)] with η hη hηδ hh
    exact ⟨hη,hηδ,hh⟩
  exact he.exists

#print axioms finite_cover_fraction
#print axioms finite_near_fraction
#print axioms vol_mono
#print axioms fraction_parameters

/-- A maximal collection of disjoint close pairs covers every close edge.
The involution is defined only by its behavior on the selected endpoints. -/
theorem near_matching (t : ℝ) (s : Finset (Space d)) :
    ∃ u : Finset (Space d), u ⊆ s ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y < t → x ∈ u ∨ y ∈ u) ∧
      ∃ τ : Space d → Space d,
        ∀ x ∈ u, τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ dist x (τ x) < t := by
  classical
  let good (u : Finset (Space d)) := ∃ τ : Space d → Space d,
    ∀ x ∈ u, τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ dist x (τ x) < t
  let a := s.powerset.filter good
  have ha : a.Nonempty := by
    exact ⟨∅,Finset.mem_filter.mpr ⟨by simp, id, by simp⟩⟩
  obtain ⟨u,hu,hu'⟩ := Finset.exists_max_image a Finset.card ha
  obtain ⟨hsub,hg⟩ := Finset.mem_filter.mp hu
  have hus := Finset.mem_powerset.mp hsub
  refine ⟨u,hus,?_,hg⟩
  intro x hx y hy hne hlt
  by_contra! h
  obtain ⟨hxu,hyu⟩ := h
  obtain ⟨τ,hτ⟩ := hg
  let v := insert x (insert y u)
  let σ (z : Space d) := if z = x then y else if z = y then x else τ z
  have hv : good v := by
    refine ⟨σ,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · simp [σ,v,hne,hne.symm,hlt]
    rcases Finset.mem_insert.mp hz with rfl|hz
    · simp [σ,v,hne,hne.symm,dist_comm z x,hlt]
    obtain ⟨hm,hi,hn,hd⟩ := hτ z hz
    have hh : ∀ w ∈ u, σ w = τ w := by
      intro w hw
      have hwx : w ≠ x := fun e => hxu (e ▸ hw)
      have hwy : w ≠ y := fun e => hyu (e ▸ hw)
      simp [σ,hwx,hwy]
    rw [hh z hz, hh _ hm]
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),hi,hn,hd⟩
  have hvs : v ⊆ s := Finset.insert_subset hx (Finset.insert_subset hy hus)
  have hmax := hu' v (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hvs,hv⟩)
  have hxv : x ∉ insert y u := by simp [hne,hxu]
  simp [v,Finset.card_insert_of_notMem hxv,Finset.card_insert_of_notMem hyu] at hmax

/-- Lower bound on the fraction of endpoints in a matching. -/
theorem finite_match_fraction (hd : 0 < d) (ht : 0 < t) (hp : p < 1)
    (hc : LP d t < (1-p)*c) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d), (∀ x ∈ s, x ∈ ball (0 : Space d) R) →
      c * vol d R < s.card → ∃ u : Finset (Space d), u ⊆ s ∧ p * s.card < u.card ∧
      ∃ τ : Space d → Space d,
        ∀ x ∈ u, τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ dist x (τ x) < t := by
  filter_upwards [finite_cover_fraction hd ht hp hc] with R hR
  intro s hb hs
  obtain ⟨u,hu,hcover,hpair⟩ := near_matching t s
  exact ⟨u,hu,hR s hb hs u hu hcover,hpair⟩

#print axioms near_matching
#print axioms finite_match_fraction

/-- Reuse the same competitor and retain a prescribed fraction of near
contacts in arbitrarily large near-optimal windows. -/
theorem equality_tight_pairs (hd : 0 < d) (hr : 0 < r)
    (h : density d r = ENNReal.ofReal (LP d r)) (ht : r < t)
    (hp : p < 1 - (r/t)^d) (hδ : 0 < δ) (hu : δ < 1) :
    ∃ f : 𝓢(Space d, ℂ), Feasible f r ∧ cost f < (1+δ^2/5)*LP d r ∧
    ∀ T : ℝ, ∃ R : ℝ, ∃ s : Finset (Space d), T < R ∧
      Separated r (s : Set (Space d)) ∧ (∀ x ∈ s, x ∈ ball (0 : Space d) R) ∧
      (1-δ)^2*LP d r*vol d (R+r) < s.card ∧
      (∀ x ∈ s, ∑ y ∈ s, loss f x y ≤ δ*(f 0).re) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖f (x-y)‖ ≤ δ*(f 0).re) ∧
      ∃ u : Finset (Space d), u ⊆ s ∧ p*s.card < u.card ∧
        ∃ τ : Space d → Space d, ∀ x ∈ u,
          τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ r ≤ dist x (τ x) ∧ dist x (τ x) < t := by
  obtain ⟨η,hη,hηδ,hc⟩ := fraction_parameters hr ht hp hδ
  have hl := lp_pos d hr
  have ht' := hr.trans ht
  have hp' := hp.trans (sub_lt_self 1 (pow_pos (div_pos hr ht') d))
  obtain ⟨M,hM⟩ := eventually_atTop.1 (finite_match_fraction hd ht' hp' hc)
  obtain ⟨f,hf,hcost,hw⟩ := equality_tight hd hr h η hη (hηδ.trans hu)
  refine ⟨f,hf,hcost.trans_le (by gcongr),?_⟩
  intro T
  obtain ⟨R,s,hR,hs,hb,hn,hsum,hnorm⟩ := hw (max T M)
  obtain ⟨hT,hM'⟩ := max_lt_iff.mp hR
  have hv : 0 ≤ vol d (R+r) := ENNReal.toReal_nonneg
  have hV := vol_mono d (le_add_of_nonneg_right (a := R) hr.le)
  have hδ' : 0 < 1 - δ := sub_pos.mpr hu
  have hA := hf.first_pos
  obtain ⟨u,hsub,hcard,τ,hclose⟩ := hM R hM'.le s hb
    ((mul_le_mul_of_nonneg_left hV (by positivity)).trans_lt hn)
  refine ⟨R,s,hT,hs,hb,lt_of_le_of_lt (by gcongr) hn,fun x hx =>
    (hsum x hx).trans (by gcongr), fun x hx y hy hne =>
    (hnorm x hx y hy hne).trans (by gcongr),u,hsub,hcard,τ,?_⟩
  intro x hx
  obtain ⟨hy,hi,hne,hdist⟩ := hclose x hx
  exact ⟨hy,hi,hne,hs (hsub hx) (hsub hy) hne,hdist⟩

#print axioms equality_tight_pairs

end Sharpness.Packing
