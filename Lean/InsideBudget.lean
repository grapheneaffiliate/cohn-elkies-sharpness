import Verified

/-! Model windows can absorb any fixed boundary allowance. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d n : ℕ} {r R T b a ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem dense_sample (S : Set (Space d)) (hu : upper S = 1) (ha : 0 < a)
    (hb : 0 < b) (hb' : b < 1) (T : ℝ) :
    ∃ R : ℝ, T < R ∧ 0 < R ∧ ∃ s : Finset (Space d),
      (s : Set (Space d)) ⊆ S ∩ ball 0 R ∧ b * vol d (R+a) < s.card := by
  by_contra! hn
  have h : upper S ≤ ENNReal.ofReal b := by
    apply window_limit d a ha S b hb
    intro ε hε
    filter_upwards [eventually_gt_atTop T,eventually_gt_atTop (0:ℝ)] with R hT hR
    intro s hs
    have hv : 0 ≤ vol d (R+a) := ENNReal.toReal_nonneg
    exact (hn R hT hR s hs).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hb.le (by simpa using hε.le)) hv)
  rw [hu,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff hb.le] at h
  exact hb'.not_ge h

theorem copy_grid (hd : d = 8 ∨ d = 24) (e : Orth d) :
    SquaredGrid 2 (copy (unitRadius d) e) := by
  rw [← radius_unit hd]
  exact (copy_shape _ e).grid hd

#print axioms dense_sample
#print axioms copy_grid

end Sharpness.Packing.Stability
