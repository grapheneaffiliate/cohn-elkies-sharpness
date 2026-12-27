import Sharpness.CECommon
import Sharpness.CEProof

/-!
# An infinite packing with persistent differences

Compactness keeps each finite block injective. Points in different
blocks may coincide. If two limit points are distinct, the corresponding
approximants are eventually distinct and pass every open neighborhood
test. Counting each block in an enlarged ball suffices for the limsup.
-/

set_option autoImplicit false
open Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ} {r : ℝ}

theorem persistent_blocks (R : ℕ → ℝ) (N : ℕ → ℕ)
    (h : ∀ m : ℕ, ∃ p : ∀ i, Fin (N i) → Space d,
      (∀ i ≤ m, ∀ j, p i j ∈ closedBall 0 (R i)) ∧
      (∀ i ≤ m, Function.Injective (p i)) ∧
      ∀ i ≤ m, ∀ j ≤ m, ∀ a b, p i a ≠ p j b →
        r ≤ dist (p i a) (p j b) ∧ Persistent r (p i a - p j b)) :
    ∃ p : ∀ i, Fin (N i) → Space d,
      (∀ i, p i ∈ Windows d (N i) r (R i)) ∧
      ∀ i j a b, p i a ≠ p j b →
        r ≤ dist (p i a) (p j b) ∧ Persistent r (p i a - p j b) := by
  choose p hp using h
  let q (m i : ℕ) := p (max m i) i
  have hq (m i : ℕ) : q m i ∈ Windows d (N i) r (R i) := by
    have hi := le_max_right m i
    refine ⟨(hp _).1 i hi,?_⟩
    intro a b hn
    have hne := ((hp _).2.1 i hi).ne hn
    exact ((hp _).2.2 i hi i hi a b hne).1
  have hk := isCompact_pi_infinite (fun i => compact_windows d (N i) r (R i))
  obtain ⟨P,hP,φ,hφ,ht⟩ := hk.tendsto_subseq (x := q) hq
  refine ⟨P,hP,?_⟩
  intro i j a b hn
  have hi := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) a
  have hj := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht j) b
  have hsub := hi.sub hj
  have hev : ∀ᶠ n : ℕ in atTop, r ≤ dist (q (φ n) i a) (q (φ n) j b) ∧
      Persistent r (q (φ n) i a - q (φ n) j b) := by
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j,
      hsub.eventually_ne (sub_ne_zero.mpr hn)] with n hni hnj hne
    have hi' := hni.trans (hφ.id_le n)
    have hj' := hnj.trans (hφ.id_le n)
    change q (φ n) i a - q (φ n) j b ≠ 0 at hne
    simp only [q,max_eq_left hi',max_eq_left hj'] at hne ⊢
    exact (hp _).2.2 i hi' j hj' a b (sub_ne_zero.mp hne)
  refine ⟨ge_of_tendsto (hi.dist hj) (hev.mono fun _ h => h.1),?_⟩
  intro U ho hx
  obtain ⟨n,hgood,hin⟩ := (hev.and (hsub.eventually (ho.eventually_mem hx))).exists
  exact hgood.2 U ho hin

private theorem lower_from_block (hr : 0 < r) {R c : ℝ} {N : ℕ}
    (hR : 0 < R) (hc : 0 < c) (hn : c * vol d R < N)
    (S : Set (Space d)) (p : Fin N → Space d)
    (hw : p ∈ Windows d N r R) (hs : ∀ i, p i ∈ S) :
    ENNReal.ofReal (c / (1+r/R)^d) ≤
      (↑(S ∩ ball 0 (R+r)).encard : ENNReal) / volume (ball (0 : Space d) (R+r)) := by
  have hp : Function.Injective p := by
    intro a b hab
    by_contra h
    have := hw.2 a b h
    rw [hab,dist_self] at this
    exact hr.not_ge this
  have he : (Set.univ : Set (Fin N)).encard ≤ (S ∩ ball 0 (R+r)).encard := by
    refine Set.encard_le_encard_of_injOn (f := p) ?_ hp.injOn
    intro i _
    exact ⟨hs i,mem_ball.mpr ((mem_closedBall.mp (hw.1 i)).trans_lt
      (lt_add_of_pos_right R hr))⟩
  rw [Set.encard_univ,ENat.card_eq_coe_fintype_card,Fintype.card_fin] at he
  have hpos := (measure_ball_pos volume (0 : Space d) (add_pos hR hr)).ne'
  conv_rhs => rw [div_eq_mul_inv,mul_comm]
  rw [← ENNReal.mul_le_iff_le_inv hpos measure_ball_lt_top.ne,
    mul_comm (volume (ball (0 : Space d) (R+r)))]
  refine le_trans ?_ (ENat.toENNReal_mono he)
  rw [ENat.toENNReal_coe,← ENNReal.ofReal_natCast]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hn.le)
  have ha : 0 < (1+r/R)^d := by positivity
  rw [window_factor d hr hR,← mul_assoc,← ENNReal.ofReal_mul (div_pos hc ha).le,
    div_mul_cancel₀ _ ha.ne',vol,ENNReal.ofReal_mul hc.le,ENNReal.ofReal_toReal measure_ball_lt_top.ne]

theorem upper_one_le_of_blocks
    (hr : 0 < r) (R c : ℕ → ℝ) (N : ℕ → ℕ)
    (hR : ∀ i, 0 < R i) (ht : Tendsto R atTop atTop)
    (hc : ∀ i, 0 < c i) (hct : Tendsto c atTop (𝓝 1))
    (hn : ∀ i, c i * vol d (R i) < N i)
    (S : Set (Space d)) (p : ∀ i, Fin (N i) → Space d)
    (hw : ∀ i, p i ∈ Windows d (N i) r (R i)) (hs : ∀ i a, p i a ∈ S) :
    1 ≤ upper S := by
  have hz : Tendsto (fun i => r / R i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hpow : Tendsto (fun i => (1+r/R i)^d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hz).pow d
  have hb : Tendsto (fun i => ENNReal.ofReal (c i / (1+r/R i)^d)) atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal (hct.div hpow one_ne_zero)
  have ht' : Tendsto (fun i => R i+r) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right hr.le) ht
  unfold upper
  refine le_trans ?_ (limsup_le_limsup_of_le ht')
  rw [← limsup_comp,← hb.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall fun i =>
    lower_from_block hr (hR i) (hc i) (hn i) S (p i) (hw i) (hs i))

theorem infinite_persistent (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (R c : ℕ → ℝ) (N : ℕ → ℕ)
    (hR : ∀ i, 0 < R i) (ht : Tendsto R atTop atTop)
    (hc : ∀ i, 0 < c i) (hct : Tendsto c atTop (𝓝 1))
    (hn : ∀ i, c i * vol d (R i) < N i)
    (h : ∀ m : ℕ, ∃ p : ∀ i, Fin (N i) → Space d,
      (∀ i ≤ m, ∀ j, p i j ∈ closedBall 0 (R i)) ∧
      (∀ i ≤ m, Function.Injective (p i)) ∧
      ∀ i ≤ m, ∀ j ≤ m, ∀ a b, p i a ≠ p j b →
        r ≤ dist (p i a) (p j b) ∧ Persistent r (p i a - p j b)) :
    ∃ S : Set (Space d), Separated r S ∧ upper S = 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Persistent r (x-y) := by
  obtain ⟨p,hw,hp⟩ := persistent_blocks R N h
  let S := ⋃ i, Set.range (p i)
  have hs : ∀ i a, p i a ∈ S :=
    fun i a => Set.mem_iUnion.mpr ⟨i,Set.mem_range_self a⟩
  have hall : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y) := by
    intro x hx y hy
    obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,b,rfl⟩ := Set.mem_iUnion.mp hy
    exact hp i j a b
  have hsep : Separated r S := fun _ hx _ hy hne => (hall _ hx _ hy hne).1
  have hu : upper S ≤ density d r := le_iSup_of_le S (le_iSup_of_le hsep le_rfl)
  refine ⟨S,hsep,le_antisymm ?_ (upper_one_le_of_blocks hr R c N hR ht hc hct hn S p hw hs),
    fun _ hx _ hy hne => (hall _ hx _ hy hne).2⟩
  simpa only [hl,ENNReal.ofReal_one] using hu.trans (cohn_elkies d hd r hr)

#print axioms persistent_blocks
#print axioms upper_one_le_of_blocks
#print axioms infinite_persistent

end Sharpness.Packing
