import Sharpness.CEPersistent

/-! A single finite configuration realizes all of the neighborhood conditions,
including those from mutually different near-optimal competitors. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Filter MeasureTheory
open scoped SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d n : ℕ} {r R : ℝ}

def Windows (d n : ℕ) (r R : ℝ) : Set (Fin n → Space d) :=
  {p | ∀ i, p i ∈ closedBall 0 R} ∩ {p | ∀ i j, i ≠ j → r ≤ dist (p i) (p j)}

theorem compact_windows (d n : ℕ) (r R : ℝ) : IsCompact (Windows d n r R) := by
  apply (isCompact_pi_infinite (fun _ : Fin n =>
    isCompact_closedBall (0 : Space d) R)).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))

theorem local_count_ratio {a δ : ℝ} {f : 𝓢(Space d, ℂ)} (ha : 0 < a) (hab : a < (1-δ)^2) (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (he : density d r = 1)
    (hδ : 0 < δ) (hu : δ ≤ 1/20) (hf : Feasible f r) (hc : cost f < 1 + δ^2/5)
    (hR : 0 < R) :
    ∃ (z : Space d) (s : Finset (Space d)), Separated r (s : Set (Space d)) ∧
      (∀ x ∈ s, x ∈ ball z R) ∧ a * vol d R < s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖f (x-y)‖ ≤ δ*(f 0).re := by
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (volume_padding d R hR ha hab)
  obtain ⟨T,t,ht,hs,hb,hn,hsmall⟩ := fixed_test_windows hd hr hl he hδ hu hf hc (max 0 M)
  obtain ⟨_,htM⟩ := max_lt_iff.mp ht
  have hvol : 0 < vol d R := ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) hR).ne'
    measure_ball_lt_top.ne
  have hlt := (hM T htM.le).trans_le (mul_le_mul_of_nonneg_left
    (vol_mono d (le_add_of_nonneg_right hr.le)) (sq_nonneg _))
  have hcount : a * vol d R * vol d (T+R) < (t.card:ℝ) * vol d R := by
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (hlt.trans hn) hvol
  obtain ⟨z,s,hst,hbz,hcard⟩ := local_average_any hb hcount
  exact ⟨z,s,(fun _ hx _ hy hn => hs (hst hx) (hst hy) hn),hbz,hcard,
    fun x hx y hy hn => hsmall x (hst hx) y (hst hy) hn⟩

variable {a : ℝ}

theorem avoid_window (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (he : density d r = 1)
    (hR : 0 < R) (hn : n ≤ ⌊a * vol d R⌋₊ + 1)
    {U : Set (Space d)} (hu : Excludable r U) :
    ∃ p ∈ Windows d n r R, ∀ i j, i ≠ j → p i - p j ∉ U := by
  obtain ⟨b,hb,H⟩ := hu
  let δ := min (1/20) (min (b/3) ((1-a)/3))
  have hδ : 0 < δ := by unfold δ; have := sub_pos.mpr ha1; positivity
  have hd1 : δ ≤ 1/20 := min_le_left _ _
  obtain ⟨f,hf,hf₁,hf₂,hf₃⟩ := H (δ^2/5) (by positivity)
  have hc : cost f < 1 + δ^2/5 := by rwa [cost,hf₁,div_one]
  have ht : δ*(f 0).re < b := by
    have hz : (f 0).re < 2 := by nlinarith
    have ht : δ ≤ b/3 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith
  have hu : δ ≤ (1-a)/3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨z,s,hs,hb',hc',hsmall⟩ := local_count_ratio ha (δ:=δ) (by nlinarith) hd hr hl he hδ hd1 hf hc hR
  have hle : n ≤ s.card := hn.trans ((Nat.floor_lt (mul_nonneg ha.le
    ENNReal.toReal_nonneg)).mpr hc')
  let p := fun i : Fin n => s.equivFin.symm (Fin.castLE hle i)
  have ne (i j : Fin n) (h : i ≠ j) : (p i).val ≠ (p j).val := by
    intro heq
    have he' := s.equivFin.symm.injective (Subtype.ext heq : p i = p j)
    exact h (Fin.ext (congrArg (fun k : Fin s.card => k.val) he'))
  refine ⟨fun i => (p i).val - z,⟨?_,?_⟩,?_⟩
  · intro i
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact (mem_ball.mp (hb' _ (p i).property)).le
  · intro i j h
    rw [dist_sub_right]
    exact hs (p i).property (p j).property (ne i j h)
  intro i j h hx
  rw [sub_sub_sub_cancel_right] at hx
  have hsep : r ≤ dist (p i).val (p j).val := hs (p i).property (p j).property (ne i j h)
  rw [dist_eq_norm] at hsep
  have hf' := hf₃ _ hx hsep
  have hu' := (Complex.abs_re_le_norm _).trans
    (hsmall _ (p i).property _ (p j).property (ne i j h))
  linarith [(abs_le.mp hu').1]

theorem common_window (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (he : density d r = 1)
    (hR : 0 < R) (hn : n ≤ ⌊a * vol d R⌋₊ + 1) :
    ∃ p ∈ Windows d n r R, ∀ i j, i ≠ j → Persistent r (p i - p j) := by
  let I := {U : Set (Space d) // IsOpen U ∧ Excludable r U}
  let W := fun U : I => {p : Fin n → Space d | ∃ i j, i ≠ j ∧ p i - p j ∈ U.val}
  have ho (U : I) : IsOpen (W U) := by
    unfold W
    simp only [Set.ofPred_exists,← exists_prop]
    exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ =>
      U.property.1.preimage ((continuous_apply i).sub (continuous_apply j))
  by_contra hn'
  have hc : Windows d n r R ⊆ ⋃ U, W U := by
    intro p hp
    by_contra hk
    apply hn'
    refine ⟨p,hp,?_⟩
    intro i j hij U hU hx hu
    exact hk (Set.mem_iUnion.mpr ⟨⟨U,hU,hu⟩,i,j,hij,hx⟩)
  obtain ⟨t,ht⟩ := (compact_windows d n r R).elim_finite_subcover W ho hc
  obtain ⟨p,hp,hh⟩ := avoid_window ha ha1 hd hr hl he hR hn
    (excludable_biUnion hr hl (fun U : I => U.val) (fun U => U.property.2) t)
  obtain ⟨U,hU,i,j,hij,hx⟩ := Set.mem_iUnion₂.mp (ht hp)
  exact hh i j hij (Set.mem_iUnion₂.mpr ⟨U,hU,hx⟩)

theorem persistent_finset (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) (hr : 0 < r)
    (hl : LP d r = 1) (he : density d r = 1) (hR : 0 < R) :
    ∃ s : Finset (Space d), a * vol d R < s.card ∧ (∀ x ∈ s, x ∈ closedBall 0 R) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y) := by
  classical
  obtain ⟨p,hp,hh⟩ := common_window ha ha1 hd hr hl he hR le_rfl
  have hi : Function.Injective p := by
    intro i j h
    by_contra hn
    have := hp.2 i j hn
    rw [h,dist_self] at this
    exact hr.not_ge this
  refine ⟨Finset.univ.image p,?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
    simpa using Nat.lt_floor_add_one (a * vol d R)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hp.1 i
  intro x hx y hy hn
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  have hij := fun h => hn (congrArg p h)
  exact ⟨hp.2 i j hij,hh i j hij⟩

#print axioms avoid_window
#print axioms common_window
#print axioms persistent_finset
end Sharpness.Packing
