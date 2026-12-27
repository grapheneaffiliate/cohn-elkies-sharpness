import Sharpness.CEPhase

/-! A dense persistent sample with a uniform budget for all insertions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter Metric MeasureTheory
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r R K a : ℝ}

theorem insertion_slack (ha : 0 < a) (ha1 : a < 1) (hk : 0 < K) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ a < (1-η) - K*((1+η)-(1-η)) := by
  let η := (1-a)/(2*(1+2*K))
  have hn : 0 < 1-a := by linarith
  have hb : η*(2*(1+2*K)) = 1-a := div_mul_cancel₀ _ (by positivity)
  have hη : 0 < η := by unfold η; positivity
  exact ⟨η,hη,by nlinarith,by nlinarith⟩

theorem insertion_budget (hd : 0 < d) (hr : 0 < r)
    (hl : LP d r = 1) (he : density d r = 1)
    (ha : 0 < a) (ha1 : a < 1) (hk : 0 < K) (hR : 0 < R) :
    ∃ T : ℝ, ∃ s : Finset (Space d), (∀ x ∈ s, x ∈ ball 0 T) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
      ∀ u : Finset (Space d), s ⊆ u → Separated r (u : Set (Space d)) →
      (∀ x ∈ u, x ∈ ball 0 (T+2*R)) →
      a * vol d R * vol d (T+2*R+R) < ((s.card:ℝ) - K*(u \ s).card) * vol d R := by
  obtain ⟨η,hη,hη1,hslack⟩ := insertion_slack ha ha1 hk
  have hpad := volume_padding d (1+3*R) (by positivity)
    (by linarith : 0 < 1-η) (by linarith : 1-η < 1-η/2)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (finite_window_bound hd hr
    (show LP d r < 1+η by linarith))
  obtain ⟨B,⟨hB,hBM⟩,hv⟩ := (((eventually_gt_atTop (0:ℝ)).and
    (eventually_gt_atTop M)).and hpad).exists
  obtain ⟨s,hs,hb,hp⟩ := persistent_finset (by linarith : 0 < 1-η/2)
    (by linarith) hd hr hl he hB
  refine ⟨B+1,s,fun x hx => closedBall_subset_ball (by linarith) (hb x hx),hp,?_⟩
  intro u hu hsep hub
  let V := vol d (B+1+2*R+R)
  have hv' : (1-η)*V < (s.card:ℝ) := by
    unfold V
    rw [show B+1+2*R+R = B+(1+3*R) by ring]
    exact hv.trans hs
  have hm : (u.card:ℝ) ≤ (1+η)*V :=
    (hM (B+1+2*R) (by linarith) u hsep hub).trans (mul_le_mul_of_nonneg_left
      (vol_mono d (by linarith)) (by linarith))
  have hvol : 0 < vol d R :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) hR).ne' measure_ball_lt_top.ne
  rw [mul_right_comm,Finset.card_sdiff_of_subset hu,Nat.cast_sub (Finset.card_le_card hu)]
  apply mul_lt_mul_of_pos_right _ hvol
  have h₁ := mul_le_mul_of_nonneg_right hslack.le (show 0 ≤ V from ENNReal.toReal_nonneg)
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub hm hv'.le) hk.le
  linarith only [hv',h₁,h₂]

#print axioms insertion_slack
#print axioms insertion_budget
end Sharpness.Packing
