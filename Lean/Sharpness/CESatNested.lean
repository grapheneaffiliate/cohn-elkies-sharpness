import Sharpness.CESaturated

/-! A single center witnessing local saturation and simultaneous density
at any finite prefix of the chosen radii. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Metric Finset
noncomputable section
namespace Sharpness.Packing
namespace Nested
variable {d : ℕ} {r : ℝ}

private theorem sat_outer (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (he : density d r = 1) (m : ℕ) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i) :
    ∃ T A : ℝ, 0 < T+A ∧ 0 < A ∧ (1/2)*vol d (T+A) < vol d (T-m-r) ∧
      ∃ s : Finset (Space d), (∀ x ∈ s, x ∈ closedBall 0 T) ∧
        (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
        (∀ y ∈ ball (0 : Space d) (T-r), ∃ x ∈ s, dist y x < r) ∧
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
  obtain ⟨U,hU,hv⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (volume_padding d (m+r+A) (by positivity) hb ha)).exists
  let T := U+m+r
  have hT : 0 < T := by unfold T; positivity
  rw [show U+(m+r+A) = T+A by unfold T; ring] at hv
  have hinner : (1/2)*vol d (T+A) < vol d (T-m-r) := by
    rw [show T-m-r = U by unfold T; ring]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg).trans_lt
      (hv.trans_le (mul_le_of_le_one_left ENNReal.toReal_nonneg ha1.le))
  obtain ⟨s,hb',hn,hp,hcov⟩ := saturated_patch hd hr hl he (hb.trans ha) ha1 hT
  have huT : U ≤ T := by unfold T; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcard := (hv.trans_le
    (mul_le_mul_of_nonneg_left (vol_mono d huT) (hb.trans ha).le)).trans hn
  refine ⟨T,A,by positivity,hA,hinner,s,fun x hx => ball_subset_closedBall (hb' x hx),hp,hcov,?_⟩
  intro i hi
  have hle : 1-slack i ≤ b := (sub_le_sub_left (hmin i (mem_range.mpr
    (by omega : i < m+1))) _).trans (le_max_right _ _)
  exact ⟨hu i hi,(mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg).trans_lt hcard⟩

theorem sat_simultaneous (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (he : density d r = 1) (m : ℕ) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    (hmax : ∀ i, ∀ s : Finset (Space d), Separated r (s : Set (Space d)) →
        ∀ z : Space d, (∀ x ∈ s, x ∈ ball z (R i)) →
          (s.card : ℝ) ≤ (1+slack i)*vol d (R i)) :
    ∃ s : Finset (Space d),
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
      ∃ z : Space d, (∀ y ∈ ball (0 : Space d) (m:ℝ), ∃ x ∈ s, dist (y+z) x < r) ∧
        ∀ i ≤ m, c i * vol d (R i) < number s (R i) z := by
  obtain ⟨T,A,hTA,hA,hinner,s,hb,hp,hcov,hn⟩ := sat_outer hd hr hl he m R hR
  let B := ball (0 : Space d) (T+A)
  let C := ball (0 : Space d) (T-m-r)
  let t := range (m+1)
  have hh (i : ℕ) (hi : i ∈ t) := D_integral s R i hb (hR i)
    (hn i (Nat.le_of_lt_succ (mem_range.mp hi))).1
    (hn i (Nat.le_of_lt_succ (mem_range.mp hi))).2
  have hv : 0 < vol d (T+A) := vpos hTA
  have hsum : (∫ z in B, ∑ i ∈ t, D s R i z) < vol d (T-m-r) := by
    rw [integral_finsetSum t (fun i hi => (hh i hi).1)]
    refine (sum_le_sum (fun i hi => (hh i hi).2)).trans_lt ?_
    rw [← sum_mul,show t = range (m+1) from rfl,sum_range_sub c]
    refine lt_trans (mul_lt_mul_of_pos_right ?_ hv) hinner
    have hc : c 0 = 1/2 := by norm_num [c]
    linarith [c_lt (m+1)]
  have hnn (z : Space d) (i : ℕ) (_ : i ∈ t) : 0 ≤ D s R i z := by
    unfold D
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_iff₀ (vpos (hR i))).mpr ?_))
    obtain ⟨u,hu,hb',he'⟩ := number_card s (R i) z
    rw [he']
    exact hmax i u (fun _ hx _ hy h => (hp _ (hu hx) _ (hu hy) h).1) z hb'
  have hex : ∃ z ∈ C, (∑ i ∈ t, D s R i z) < 1 := by
    by_contra! h
    have hsub : C ⊆ B := ball_subset_ball (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hi : IntegrableOn (C.indicator (fun _ => (1:ℝ))) B volume :=
      (integrableOn_const measure_ball_lt_top.ne).indicator measurableSet_ball
    have hle := setIntegral_mono_on hi (integrable_finsetSum t fun i hi => (hh i hi).1)
      measurableSet_ball (by
        intro z _
        by_cases hz : z ∈ C
        · rw [Set.indicator_of_mem hz]
          exact h z hz
        rw [Set.indicator_of_notMem hz]
        exact sum_nonneg (hnn z))
    rw [setIntegral_indicator measurableSet_ball,Set.inter_eq_right.mpr hsub,
      setIntegral_const,smul_eq_mul,mul_one] at hle
    exact hsum.not_ge hle
  obtain ⟨z,hz,hz'⟩ := hex
  refine ⟨s,hp,z,?_,?_⟩
  · intro y hy
    apply hcov
    have hyz : dist (y+z) z < (m:ℝ) := by simpa [mem_ball] using hy
    rw [mem_ball]
    linarith [mem_ball.mp hz,dist_triangle (y+z) z 0]
  intro i hi
  have h := (single_le_sum (hnn z) (mem_range.mpr (by omega : i < m+1))).trans_lt hz'
  rw [D,mul_comm,← lt_div_iff₀ (by positivity : (0:ℝ) < i+2)] at h
  apply (lt_div_iff₀ (vpos (hR i))).mp
  unfold c
  linarith [slack_pos i]

#print axioms sat_simultaneous
end Nested
end Sharpness.Packing
