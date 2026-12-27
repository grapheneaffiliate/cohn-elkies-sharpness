import Sharpness.CENested

/-! From equality to one packing of upper density one satisfying all
persistent pair constraints, without assuming that either extremum is attained. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Metric Finset
open scoped SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
namespace Nested
variable {d : ℕ} {r : ℝ}

theorem outer (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (he : density d r = 1)
    (m : ℕ) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i) :
    ∃ T A : ℝ, 0 < T+A ∧ ∃ s : Finset (Space d), (∀ x ∈ s, x ∈ closedBall 0 T) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
      ∀ i ≤ m, R i ≤ A ∧ (1-slack i)*vol d (T+A) < s.card := by
  let t := range (m+1)
  have ht : t.Nonempty := ⟨m,mem_range.mpr (by omega)⟩
  let A := t.sup' ht R
  have hu (i) (hi : i ≤ m) : R i ≤ A := le_sup' R (mem_range.mpr (by omega : i < m+1))
  have hA := (hR m).trans_le (hu m le_rfl)
  obtain ⟨j,hj,hmin⟩ := exists_min_image t slack ht
  let b := max (1/2) (1-slack j)
  have hb : 0 < b := lt_max_of_lt_left (by norm_num)
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith [slack_pos j])
  obtain ⟨a,ha,ha1⟩ := exists_between hb1
  obtain ⟨T,hT,hv⟩ := ((eventually_gt_atTop (0:ℝ)).and (volume_padding d A hA hb ha)).exists
  obtain ⟨s,hn,hb',hp⟩ := persistent_finset (hb.trans ha) ha1 hd hr hl he hT
  refine ⟨T,A,by positivity,s,hb',hp,?_⟩
  intro i hi
  have hle : 1-slack i ≤ b := (sub_le_sub_left (hmin i (mem_range.mpr
    (by omega : i < m+1))) _).trans (le_max_right _ _)
  exact ⟨hu i hi,(mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg).trans_lt
    (hv.trans hn)⟩

theorem simultaneous (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (he : density d r = 1)
    (m : ℕ) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    (hmax : ∀ i, ∀ s : Finset (Space d), Separated r (s : Set (Space d)) →
        ∀ z : Space d, (∀ x ∈ s, x ∈ ball z (R i)) →
          (s.card : ℝ) ≤ (1+slack i)*vol d (R i)) :
    ∃ s : Finset (Space d),
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
      ∃ z, ∀ i ≤ m, c i * vol d (R i) < number s (R i) z := by
  obtain ⟨T,A,hA,s,hb,hp,hn⟩ := outer hd hr hl he m R hR
  let B := ball (0:Space d) (T+A)
  let t := range (m+1)
  have hh (i : ℕ) (hi : i ∈ t) := D_integral s R i hb (hR i)
    (hn i (Nat.le_of_lt_succ (mem_range.mp hi))).1
    (hn i (Nat.le_of_lt_succ (mem_range.mp hi))).2
  have hv : 0 < vol d (T+A) := vpos hA
  have hsum : (∫ z in B, ∑ i ∈ t, D s R i z) < vol d (T+A) := by
    rw [integral_finsetSum t (fun i hi => (hh i hi).1)]
    refine (sum_le_sum (fun i hi => (hh i hi).2)).trans_lt ?_
    rw [← sum_mul,show t = range (m+1) from rfl,sum_range_sub c]
    exact mul_lt_of_lt_one_left hv (by linarith [c_lt (m+1),c_pos 0])
  have hex : ∃ z : Space d, (∑ i ∈ t, D s R i z) < 1 := by
    by_contra! h
    have hle := setIntegral_mono_on (integrableOn_const (C := (1:ℝ))
      (show volume B ≠ ⊤ from measure_ball_lt_top.ne))
      (integrable_finsetSum t fun i hi => (hh i hi).1) measurableSet_ball (fun z _ => h z)
    rw [setIntegral_const,smul_eq_mul,mul_one] at hle
    exact hsum.not_ge hle
  obtain ⟨z,hz⟩ := hex
  have hnn (i : ℕ) (_ : i ∈ t) : 0 ≤ D s R i z := by
    unfold D
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀ (vpos (hR i))).mpr ?_))
    obtain ⟨u,hu,hb',he'⟩ := number_card s (R i) z
    rw [he']
    exact hmax i u (fun _ hx _ hy h => (hp _ (hu hx) _ (hu hy) h).1) z hb'
  refine ⟨s,hp,z,?_⟩
  intro i hi
  have h := (single_le_sum hnn (mem_range.mpr (by omega : i < m+1))).trans_lt hz
  rw [D,mul_comm,← lt_div_iff₀ (by positivity : (0:ℝ) < i+2)] at h
  apply (lt_div_iff₀ (vpos (hR i))).mp
  unfold c
  linarith [slack_pos i]

end Nested
open Nested

theorem special_packing {d : ℕ} {r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hl : LP d r = 1) (he : density d r = 1) :
    ∃ S : Set (Space d), Separated r S ∧ upper S = 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Persistent r (x-y) := by
  classical
  obtain ⟨R,hR,ht,hmax⟩ := radii hd hr hl
  let N (i : ℕ) := ⌊c i * vol d (R i)⌋₊+1
  have hn (i : ℕ) : c i * vol d (R i) < N i := by
    simpa [N] using Nat.lt_floor_add_one (c i * vol d (R i))
  refine infinite_persistent hd hr hl R c N hR ht c_pos c_lim hn ?_
  intro m
  obtain ⟨s,hp,z,hz⟩ := simultaneous hd hr hl he m R hR hmax
  have ex (i : ℕ) : ∃ q : Fin (N i) → Space d, i ≤ m →
      Function.Injective q ∧ ∀ a, q a ∈ s ∧ q a ∈ ball z (R i) := by
    by_cases hi : i ≤ m
    · obtain ⟨t,hts,hb,hc⟩ := number_card s (R i) z
      have hle : N i ≤ t.card :=
        (Nat.floor_lt (mul_pos (c_pos i) (vpos (hR i))).le).mpr ((hz i hi).trans_eq hc)
      let q := fun a : Fin (N i) => t.equivFin.symm (Fin.castLE hle a)
      refine ⟨fun a => (q a).val,fun _ => ⟨?_,fun a => ⟨hts (q a).property,hb _ (q a).property⟩⟩⟩
      intro a b hab
      have he' := t.equivFin.symm.injective (Subtype.ext hab : q a = q b)
      exact Fin.ext (congrArg (fun j : Fin t.card => j.val) he')
    exact ⟨fun _ => 0,fun h => (hi h).elim⟩
  choose q hq using ex
  refine ⟨fun i a => q i a-z,?_,?_,?_⟩
  · intro i hi a
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact (mem_ball.mp ((hq i hi).2 a).2).le
  · exact fun i hi _ _ h => (hq i hi).1 (sub_left_injective h)
  intro i hi j hj a b h
  rw [dist_sub_right,sub_sub_sub_cancel_right]
  exact hp _ ((hq i hi).2 a).1 _ ((hq j hj).2 b).1
    (fun hh => h (congrArg (fun x => x-z) hh))

theorem exact_common_packing {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    (he : density d a = ENNReal.ofReal (LP d a)) :
    ∃ S : Set (Space d), Separated (unitRadius d) S ∧ upper S = 1 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Persistent (unitRadius d) (x-y) ∧
        ∀ f : 𝓢(Space d, ℂ), Feasible f (unitRadius d) → cost f = 1 → f (x-y) = 0 := by
  obtain ⟨S,hs,hu,hp⟩ := special_packing hd (unitRadius_pos d) (lp_unit d hd)
    ((sharp_iff_unit d hd a ha).mp he)
  refine ⟨S,hs,hu,?_⟩
  intro x hx y hy h
  exact ⟨hp _ hx _ hy h,fun _ hf hc =>
    persistent_zero (by rw [← dist_eq_norm];exact hs hx hy h) (hp _ hx _ hy h) hf hc⟩

#print axioms Nested.simultaneous
#print axioms special_packing
#print axioms exact_common_packing
end Sharpness.Packing
