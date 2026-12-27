import Sharpness.CEQuiet

/-! Removing a boundary layer of fixed thickness preserves a strict density gap. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric MeasureTheory Filter
namespace Sharpness.Packing

private theorem shell_mass {d : ℕ} {r L R : ℝ} (hr : 0 < r) (hL : 0 < L)
    (u : Finset (Space d)) (hu : Separated r (u : Set (Space d)))
    (h : ∀ x ∈ u, R-L ≤ dist x 0 ∧ dist x 0 ≤ R) :
    (u.card : ℝ) * vol d (r/2) ≤ vol d (R+r) - vol d (R-L-r) := by
  let B := fun x : Space d => ball x (r/2)
  have hd : Set.PairwiseDisjoint (u : Set (Space d)) B := by
    intro x hx y hy hne
    exact ball_disjoint_ball (by rw [add_halves]; exact hu hx hy hne)
  have hs : (⋃ x ∈ u, B x) ⊆ ball 0 (R+r) \ ball 0 (R-L-r) := by
    intro y hy
    obtain ⟨x,hx,hyx⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨ha,hb⟩ := h x hx
    have hdist : dist y x < r/2 := mem_ball.mp hyx
    exact ⟨mem_ball.mpr (by linarith only [hr,hb,hdist,dist_triangle y x 0]),
      fun hy' => by linarith only [hr,ha,hdist,mem_ball.mp hy',dist_triangle_left x 0 y]⟩
  have hi : ball (0 : Space d) (R-L-r) ⊆ ball 0 (R+r) :=
    ball_subset_ball (by linarith)
  have hvol := measureReal_mono (μ:=volume) hs
    (measure_ne_top_of_subset Set.sdiff_subset measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),
    measureReal_sdiff hi measurableSet_ball measure_ball_lt_top.ne] at hvol
  have hv (x : Space d) : volume.real (B x) = vol d (r/2) := by
    exact congrArg ENNReal.toReal (Measure.addHaar_ball_center volume x (r/2))
  simp only [hv,Finset.sum_const,nsmul_eq_mul] at hvol
  exact hvol

theorem trim_dense {d : ℕ} {r : ℝ} (hr : 0 < r) (L : ℝ) (hL : 0 < L) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d), (∀ x ∈ s, x ∈ closedBall 0 R) →
      Separated r (s : Set (Space d)) → (31:ℝ)/32 * vol d R < s.card →
      ∃ t : Finset (Space d), t ⊆ s ∧ (∀ x ∈ t, x ∈ ball 0 (R-L)) ∧
        (15:ℝ)/16 * vol d R < t.card := by
  classical
  have hv : 0 < vol d (r/2) := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Space d) (half_pos hr)).ne' measure_ball_lt_top.ne
  have ht : Tendsto (fun R : ℝ => R-L-r) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [eventually_ge_atTop (a+L+r)] with R hR
    linarith
  have hpad := volume_padding d (L+r+r) (by positivity) one_pos
    (show (1:ℝ) < 1 + vol d (r/2) / 32 by linarith)
  filter_upwards [ht.eventually hpad] with R hp
  rw [one_mul,show R-L-r+(L+r+r) = R+r by ring] at hp
  intro s hb hs hc
  let t := s.filter (fun x => dist x 0 < R-L)
  have hts : t ⊆ s := Finset.filter_subset _ _
  refine ⟨t,hts,fun _ hx => mem_ball.mpr (Finset.mem_filter.mp hx).2,?_⟩
  have hu : Separated r ((s \ t : Finset (Space d)) : Set (Space d)) :=
    fun _ hx _ hy => hs (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
  have hmass := shell_mass (R:=R) hr hL (s \ t) hu (by
    intro x hx
    obtain ⟨hxs,hxt⟩ := Finset.mem_sdiff.mp hx
    exact ⟨le_of_not_gt fun h => hxt (Finset.mem_filter.mpr ⟨hxs,h⟩),
      mem_closedBall.mp (hb x hxs)⟩)
  have hmono : vol d (R-L-r) ≤ vol d R :=
    ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball (by linarith)))
  have hsmall : ((s \ t).card : ℝ) < vol d R / 32 := by
    apply lt_of_mul_lt_mul_right _ hv.le
    linarith only [hmass,hp,mul_le_mul_of_nonneg_right hmono hv.le]
  rw [Finset.card_sdiff_of_subset hts,Nat.cast_sub (Finset.card_le_card hts)] at hsmall
  linarith only [hc,hsmall]

#print axioms trim_dense
end Sharpness.Packing
