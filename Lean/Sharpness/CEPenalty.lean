import Sharpness.CEPhase

/-! Finding a dense subwindow while penalizing a second finite set. -/

set_option autoImplicit false
open MeasureTheory Metric
namespace Sharpness.Packing

variable {d : ℕ}

/-- Select a center in the enlarged ball. The penalty counts all points of
`u` in the selected window, with no sign restrictions on `K` or `c`. -/
theorem penalty_average {T R c K : ℝ} {s u : Finset (Space d)}
    (hs : ∀ x ∈ s, x ∈ ball (0 : Space d) T)
    (hu : ∀ x ∈ u, x ∈ ball (0 : Space d) T)
    (h : c * vol d (T+R) < (s.card - K*u.card) * vol d R) :
    ∃ z ∈ ball (0 : Space d) (T+R), ∃ t : Finset (Space d), t ⊆ s ∧
      (∀ x ∈ t, x ∈ ball z R) ∧
      c + K * ((u.filter (fun x => dist x z < R)).card : ℝ) < t.card := by
  classical
  let B := ball (0 : Space d) (T+R)
  let f (x : Space d) := (ball x R).indicator (fun _ => (1 : ℝ))
  let F (v : Finset (Space d)) (z : Space d) := ∑ x ∈ v, f x z
  have hB : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hi (v : Finset (Space d)) (x : Space d) (_ : x ∈ v) : IntegrableOn (f x) B volume :=
    (integrableOn_const hB).indicator measurableSet_ball
  have hF (v : Finset (Space d)) : IntegrableOn (F v) B volume :=
    integrable_finsetSum _ (hi v)
  have he (v : Finset (Space d)) (hv : ∀ x ∈ v, x ∈ ball (0 : Space d) T) :
      (∫ z in B, F v z) = v.card * vol d R := by
    have hfx (x : Space d) (hx : x ∈ v) : (∫ z in B, f x z) = vol d R := by
      have hsub : ball x R ⊆ B := ball_subset_ball'
        (by rw [add_comm R]; exact add_le_add_left (mem_ball.mp (hv x hx)).le _)
      unfold f
      rw [setIntegral_indicator measurableSet_ball,Set.inter_eq_right.mpr hsub,
        setIntegral_const,smul_eq_mul,mul_one,measureReal_def,Measure.addHaar_ball_center]
      rfl
    unfold F
    rw [integral_finsetSum v (hi v),Finset.sum_congr rfl hfx,Finset.sum_const,nsmul_eq_mul]
  have hc (v : Finset (Space d)) (z : Space d) :
      F v z = ((v.filter (fun x => dist x z < R)).card : ℝ) := by
    unfold F
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp only [f,Set.indicator,mem_ball,dist_comm z x]
  by_contra! hnone
  have hpoint (z : Space d) (hz : z ∈ B) : F s z - K * F u z ≤ c := by
    rw [sub_le_iff_le_add,hc,hc]
    exact hnone z hz (s.filter (fun x => dist x z < R)) (Finset.filter_subset _ _)
      (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hle := setIntegral_mono_on ((hF s).sub ((hF u).const_mul K))
    (integrableOn_const (C := c) hB) measurableSet_ball hpoint
  simp only [Pi.sub_apply] at hle
  rw [integral_sub (hF s) ((hF u).const_mul K),integral_const_mul,he s hs,he u hu,
    setIntegral_const,smul_eq_mul,mul_comm _ c,← mul_assoc,← sub_mul] at hle
  exact h.not_ge hle

#print axioms penalty_average

end Sharpness.Packing
