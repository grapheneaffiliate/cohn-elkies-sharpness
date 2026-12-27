import StbAction

/-! Converting an unpadded near-optimal count into a padded density estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem padded_count (hd : 0 < d) (hr : 0 < r) (hR : 0 < R) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ s : Finset (Space d), Separated r (s : Set (Space d)) →
      (∀ x ∈ s, x ∈ ball 0 T) → (LP d r-ε/2) * vol d T ≤ s.card →
      |(s.card:ℝ) / vol d (T+R) - LP d r| < ε := by
  have pad : ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, (LP d r-ε/2) * vol d T ≤ n →
      (LP d r-ε) * vol d (T+R) < n := by
    by_cases h : 0 < LP d r - ε
    · filter_upwards [volume_padding d R hR h
        (show LP d r-ε < LP d r-ε/2 by linarith)] with T ht
      exact fun n hn => ht.trans_le hn
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    intro n hn
    have hv := volume_pos d (add_pos hT hR)
    rcases lt_or_eq_of_le (le_of_not_gt h) with hlt|heq
    · exact (mul_neg_of_neg_of_pos hlt hv).trans_le (Nat.cast_nonneg _)
    rw [heq,zero_mul]
    exact lt_of_lt_of_le (mul_pos (by linarith) (volume_pos d hT)) hn
  have hu := finite_window_bound hd hr (show LP d r < LP d r+ε/2 by linarith)
  filter_upwards [pad,hu,eventually_gt_atTop (0:ℝ)] with T hp hm hT
  intro s hs hb hn
  have hv := volume_pos d (add_pos hT hR)
  have hlo := (lt_div_iff₀ hv).mpr (hp s.card hn)
  have hC : 0 < LP d r+ε/2 := by have h := lp_pos d hr; positivity
  have hhi := (div_le_iff₀ hv).mpr ((hm s hs hb).trans
    (mul_le_mul_of_nonneg_left (vol_mono d (le_add_of_nonneg_right hR.le)) hC.le))
  rw [abs_lt]
  constructor <;> linarith

#print axioms padded_count
end Sharpness.Packing.Stability
