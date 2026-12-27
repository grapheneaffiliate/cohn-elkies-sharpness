import RgdVague

/-! Match every point in a window and capture all nonzero test contributions from the other configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem observe_sum {φ : Space d → ℝ} (ha : ∀ x ∈ s, x ∈ S)
    (hb : ∀ x ∈ S, φ x ≠ 0 → x ∈ s) : observe S φ = ∑ x ∈ s, φ x := by
  unfold observe
  rw [tsum_eq_sum (s := s) _]
  · exact sum_congr rfl fun x hx => Set.indicator_of_mem (ha x hx) φ
  intro x hx
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h]
    exact by_contra fun hn => hx (hb x h hn)
  exact Set.indicator_of_notMem h φ

theorem match_window (hs : Separated r S) (hx : Separated r X)
    (he : (s : Set (Space d)) = S ∩ ball 0 (R+1))
    (hδ : δ ≤ 1) (hδ' : δ ≤ r/2) (hc : Close (R+1) δ S X) :
    ∃ p : Space d → Space d, Set.InjOn p (s : Set (Space d)) ∧
      (∀ x ∈ s, p x ∈ X ∧ dist x (p x) < δ) ∧
      (∀ y ∈ X, ‖y‖ < R → ∃ x ∈ s, p x = y) := by
  have h : ∀ x ∈ s, ∃ y ∈ X, dist x y < δ := by
    intro x h
    have hx' := he.subset h
    exact hc.1 x hx'.1 (by simpa using hx'.2)
  choose! p hp ht using h
  refine ⟨p,?_,fun x h => ⟨hp x h,ht x h⟩,?_⟩
  · intro x h1 y h2 hxy
    by_contra ne
    have hd := dist_triangle_right x y (p x)
    rw [hxy] at hd
    have hd' := ht x h1
    rw [hxy] at hd'
    linarith [ht y h2,hs (he.subset h1).1 (he.subset h2).1 ne]
  intro y hy hy'
  obtain ⟨x,hx',hd⟩ := hc.2 y hy (by linarith)
  have hm : x ∈ s := by
    refine he.symm.subset ⟨hx',mem_ball.mpr ?_⟩
    rw [dist_zero_right]
    rw [dist_comm,dist_eq_norm] at hd
    linarith [norm_sub_norm_le x y]
  refine ⟨x,hm,?_⟩
  by_contra ne
  linarith [hx (hp x hm) hy ne,dist_triangle_left (p x) y x,ht x hm,dist_comm y x,
    dist_comm (p x) x]

theorem observe_continuous (hr : 0 < r) (hs : Separated r S) {φ : Space d → ℝ}
    (ht : HasCompactSupport φ) (hc : Continuous φ) (hε : 0 < ε) :
    ∃ T δ : ℝ, 0 < T ∧ 0 < δ ∧ ∀ X, Separated r X → Close T δ S X →
      dist (observe X φ) (observe S φ) < ε := by
  classical
  obtain ⟨t,hsub⟩ := ht.isCompact.isBounded.subset_ball 0
  let R := max t 0
  have hp : 0 < R+1 := by unfold R; positivity
  have hw (x : Space d) (hx : φ x ≠ 0) : ‖x‖ < R := by
    have h := hsub (subset_closure (show x ∈ Function.support φ from hx))
    rw [mem_ball,dist_zero_right] at h
    exact h.trans_le (le_max_left _ _)
  obtain ⟨s,he,_⟩ := count_finite hr hs (R+1)
  let a := ε/(s.card+1:ℝ)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ,hδ,h⟩ := uniformContinuous_iff.mp (ht.uniformContinuous_of_continuous hc) _ ha
  refine ⟨R+1,min δ (min 1 (r/2)),hp,by positivity,fun X hx hh => ?_⟩
  obtain ⟨p,hi,hm,hp'⟩ := match_window hs hx he
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) hh
  have hv : observe X φ = ∑ x ∈ s, φ (p x) := by
    rw [observe_sum (s := s.image p),sum_image hi]
    · rintro _ hy
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
      exact (hm x hx').1
    exact fun y hy hne => mem_image.mpr (hp' y hy (hw y hne))
  have hs' : observe S φ = ∑ x ∈ s, φ x := by
    apply observe_sum (fun x hx' => (he.subset hx').1)
    intro x hx' hn
    exact he.symm.subset ⟨hx',by simpa using (show ‖x‖ < R+1 by linarith [hw x hn])⟩
  rw [dist_comm,Real.dist_eq,hv,hs',← sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, a := sum_le_sum fun x hx' => by
      rw [← Real.dist_eq]
      exact (h ((hm x hx').2.trans_le (min_le_left _ _))).le
    _ = s.card * a := by rw [sum_const,nsmul_eq_mul]
    _ < (s.card+1:ℝ) * a := mul_lt_mul_of_pos_right (by linarith) ha
    _ = ε := mul_div_cancel₀ ε (by positivity)


#print axioms observe_sum
#print axioms match_window
#print axioms observe_continuous
end Sharpness.Packing.Rigidity
