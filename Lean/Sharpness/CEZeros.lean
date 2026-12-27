import Sharpness.CEBoth
import Sharpness.CEPairs

/-!
# Necessary zeros of an attained Cohn–Elkies optimum

The boundary sphere argument uses only the test function and the strict
dependence of the LP value on separation. The window estimates apply to
every sufficiently full ball and keep the original rows before deletion.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Metric
open scoped FourierTransform SchwartzMap Topology
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ} {f : 𝓢(Space d, ℂ)}

/-- Every inner annulus touching the separation sphere contains a positive value. -/
theorem optimal_positive_inside (hd : 0 < d) (hr : 0 < r) (hf : Feasible f r)
    (hc : cost f = LP d r) (s : ℝ) (hs : s < r) :
    ∃ y : Space d, s ≤ ‖y‖ ∧ ‖y‖ < r ∧ 0 < (f y).re := by
  by_contra! h
  let u := max (r/2) s
  have hu : 0 < u := lt_max_of_lt_left (by linarith)
  have hu' : u < r := max_lt (by linarith) hs
  have hfu : Feasible f u := by
    refine { hf with tail := ?_ }
    intro y hy
    rcases lt_or_ge ‖y‖ r with hy'|hy'
    · exact h y ((le_max_right _ _).trans hy) hy'
    · exact hf.tail y hy'
  have he : LP d u ≤ cost f := csInf_le (ratios_bdd (Space d) u) ⟨f,hfu,rfl⟩
  exact (lp_strict_anti hd hu hu').not_ge (he.trans_eq hc)

/-- Boundary vanishing holds independently of packing attainment or LP sharpness. -/
theorem optimal_boundary_zero (hd : 0 < d) (hr : 0 < r) (hf : Feasible f r)
    (hc : cost f = LP d r) (x : Space d) (hx : ‖x‖ = r) : f x = 0 := by
  apply Complex.ext
  · change (f x).re = 0
    refine le_antisymm (hf.tail x hx.ge) ?_
    by_contra! hn
    have hcont : Continuous (fun y : Space d => (f y).re) := by fun_prop
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
      (hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hn))
    obtain ⟨y,hs,hy,hpos⟩ := optimal_positive_inside hd hr hf hc (r-δ/2) (by linarith)
    let t := ‖y‖/r
    have ht : t*r = ‖y‖ := div_mul_cancel₀ _ hr.ne'
    have ht' : t < 1 := (div_lt_one hr).mpr hy
    have hnorm : ‖t • x‖ = ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hr.le), hx]
      exact ht
    have hdist : t • x ∈ ball x δ := by
      have he : (t-1) • x = t • x - x := by rw [sub_smul, one_smul]
      rw [mem_ball, dist_eq_norm_sub, ← he, norm_smul, hx,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht')]
      linarith
    have hv : (f (t • x)).re < 0 := hball hdist
    rw [hf.radial hnorm] at hv
    exact hpos.not_ge hv.le
  · exact hf.real x

#print axioms optimal_positive_inside
#print axioms optimal_boundary_zero

/-- The number of bad rows is small in every sufficiently dense and large window. -/
theorem optimal_rows (hd : 0 < d) (hr : 0 < r) (hf : Feasible f r)
    (hc : cost f = LP d r) {δ : ℝ} (hδ : 0 < δ) (hu : δ < 1) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d), Separated r (s : Set (Space d)) →
      (∀ x ∈ s, x ∈ ball (0 : Space d) R) →
      (1-δ^2/5)*LP d r * vol d (R+r) < s.card →
      ∃ t : Finset (Space d), t ⊆ s ∧ (1-δ)*(s.card : ℝ) < t.card ∧
        (∀ x ∈ t, ∑ y ∈ s, loss f x y ≤ δ*(f 0).re) ∧
        (∀ x ∈ t, ∀ y ∈ s, x ≠ y → ‖f (x-y)‖ ≤ δ*(f 0).re) := by
  have hη : 0 < δ^2/5 := by positivity
  have hc' : cost f < (1+δ^2/5)*LP d r := by
    rw [hc]
    exact lt_mul_of_one_lt_left (lp_pos d hr) (lt_add_of_pos_right _ hη)
  filter_upwards [window_estimate hd hf (positive_energy hf) (δ^2/5) hη] with R hR
  intro s hs hball hn
  have he : defect f s < δ^2*s.card*(f 0).re := by
    linarith only [loss_algebra hη (by nlinarith) ENNReal.toReal_nonneg (lp_pos d hr)
      hf.first_pos hc' hn (hR s hball)]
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
  have hsmall (x) (hx : x ∈ t) : L x ≤ δ*(f 0).re :=
    le_of_not_gt (Finset.mem_filter.mp hx).2
  refine ⟨t,hts,by linarith,hsmall,?_⟩
  · intro x hx y hy ne
    have hy' := (Finset.single_le_sum (f := fun y => loss f x y)
      (fun z hz => loss_nonneg hf hs x z (hts hx) hz) hy).trans (hsmall x hx)
    rw [loss, ite_eq_right ne] at hy'
    have hreal : (((f (x-y)).re : ℝ) : ℂ) = f (x-y) := by
      simpa [hf.real] using Complex.re_add_im (f (x-y))
    rw [← hreal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (hf.tail _ (by rw [← dist_eq_norm_sub]; exact hs (hts hx) hy ne))]
    exact hy'

#print axioms optimal_rows

/-- A fixed optimal competitor works for every accuracy and arbitrarily large thresholds.
Each selected row is small against all of the initial high-count window. -/
theorem optimal_windows (hd : 0 < d) (hr : 0 < r) (hf : Feasible f r)
    (hc : cost f = LP d r) {S : Set (Space d)} (hw : DenseWindows r S)
    {δ : ℝ} (hδ : 0 < δ) (hu : δ < 1) (T : ℝ) :
    ∃ R : ℝ, ∃ t : Finset (Space d), T < R ∧ (t : Set (Space d)) ⊆ S ∧
      Separated r (t : Set (Space d)) ∧ (∀ x ∈ t, x ∈ ball (0 : Space d) R) ∧
      (1-δ)^2*LP d r*vol d (R+r) < t.card ∧
      (∀ x ∈ t, ∑ y ∈ t, loss f x y ≤ δ*(f 0).re) ∧
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ‖f (x-y)‖ ≤ δ*(f 0).re) := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 (optimal_rows hd hr hf hc hδ hu)
  obtain ⟨R,s,hR,hsS,hsep,hb,hc'⟩ :=
    hw (δ^2/5) (by positivity) (by nlinarith) (max T U)
  obtain ⟨ht,hu'⟩ := max_lt_iff.mp hR
  obtain ⟨t,hts,hn,hsmall,hpair⟩ := hU R hu'.le s hsep hb hc'
  refine ⟨R,t,ht,fun _ hx => hsS (hts hx),fun _ hx _ hy ne => hsep (hts hx) (hts hy) ne,
    fun x hx => hb x (hts hx),?_,?_,fun x hx y hy ne => hpair x hx y (hts hy) ne⟩
  · have hp := lp_pos d hr
    have hv : 0 ≤ vol d (R+r) := ENNReal.toReal_nonneg
    have hδ' : 1-δ ≤ 1-δ^2/5 := by nlinarith
    have hz : 0 < 1-δ := by linarith
    calc
      _ = (1-δ)*((1-δ)*LP d r*vol d (R+r)) := by ring
      _ ≤ (1-δ)*((1-δ^2/5)*LP d r*vol d (R+r)) := by gcongr
      _ < (1-δ)*(s.card:ℝ) := by gcongr
      _ < _ := hn
  · intro x hx
    exact (Finset.sum_le_sum_of_subset_of_nonneg hts
      (fun y hy _ => loss_nonneg hf hsep x y (hts hx) hy)).trans (hsmall x hx)

#print axioms optimal_windows

/-- Every sharp packing has arbitrarily large windows approaching LP density with
small losses for the same fixed test and a prescribed proportion of near contacts. -/
theorem optimal_contact_windows (hd : 0 < d) (hr : 0 < r) (hf : Feasible f r)
    (hc : cost f = LP d r) {S : Set (Space d)} (hS : Separated r S)
    (he : upper S = ENNReal.ofReal (LP d r))
    {t p δ : ℝ} (ht : r < t) (hp : p < 1 - (r/t)^d) (hδ : 0 < δ) (T : ℝ) :
    ∃ R : ℝ, ∃ s : Finset (Space d), T < R ∧ (s : Set (Space d)) ⊆ S ∧
      Separated r (s : Set (Space d)) ∧ (∀ x ∈ s, x ∈ ball (0 : Space d) R) ∧
      (1-δ)*LP d r*vol d (R+r) < s.card ∧
      (∀ x ∈ s, ∑ y ∈ s, loss f x y < δ*(f 0).re) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖f (x-y)‖ < δ*(f 0).re) ∧
      ∃ u : Finset (Space d), u ⊆ s ∧ p * s.card < u.card ∧
        ∀ x ∈ u, ∃ y ∈ s, x ≠ y ∧ r ≤ dist x y ∧ dist x y < t := by
  obtain ⟨η,hη,hη',hcost⟩ := fraction_parameters hr ht hp
    (show 0 < min (δ/2) 1 by positivity)
  obtain ⟨hηδ,hη1⟩ := lt_min_iff.mp hη'
  have ht' := hr.trans ht
  have hp' : p < 1 := hp.trans (sub_lt_self _ (pow_pos (div_pos hr ht') d))
  obtain ⟨U,hU⟩ := eventually_atTop.1 (finite_near_fraction hd ht' hp' hcost)
  obtain ⟨R,s,hR,hsS,hsep,hb,hn,hrows,hpairs⟩ :=
    optimal_windows hd hr hf hc (within_windows hr hS he) hη hη1 (max T U)
  obtain ⟨hT,hRU⟩ := max_lt_iff.mp hR
  have hL := lp_pos d hr
  have hV : 0 ≤ vol d (R+r) := ENNReal.toReal_nonneg
  have hn' : (1-η)^2*LP d r*vol d R < s.card :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (vol_mono d (le_add_of_nonneg_right hr.le))
      (by positivity)) hn
  obtain ⟨u,hus,hp'',hu⟩ := hU R hRU.le s hb hn'
  have hlt := mul_lt_mul_of_pos_right (show η < δ by linarith) hf.first_pos
  refine ⟨R,s,hT,hsS,hsep,hb,?_,fun x hx => (hrows x hx).trans_lt hlt,
    fun x hx y hy hne => (hpairs x hx y hy hne).trans_lt hlt,u,hus,hp'',?_⟩
  · have h : 1-δ ≤ (1-η)^2 := by nlinarith
    exact lt_of_le_of_lt (by gcongr) hn
  · intro x hx
    obtain ⟨y,hy,hne,hxy⟩ := hu x hx
    exact ⟨y,hy,hne,hsep (hus hx) hy hne,hxy⟩

#print axioms optimal_contact_windows

end Sharpness.Packing
