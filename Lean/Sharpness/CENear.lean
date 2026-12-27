import Sharpness.CELimit
import Sharpness.CECross

/-!
# Witness windows arbitrarily far out

Under equality of the two density extrema, each relative error gives
arbitrarily large finite separated configurations. The comparison
uses the volume at the enlarged radius R+r. It does not posit any
packing realizing the supremum or any function attaining the infimum.
-/

set_option autoImplicit false

namespace Sharpness.Packing
open Filter MeasureTheory

theorem near_windows (d : ℕ) (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (h : ENNReal.ofReal c < density d r) (T : ℝ) :
    ∃ (R : ℝ) (s : Finset (Space d)), T < R ∧ Separated r (s : Set (Space d)) ∧
      (∀ x ∈ s, x ∈ Metric.ball (0 : Space d) R) ∧
      c * (volume (Metric.ball (0 : Space d) (R+r))).toReal < (s.card : ℝ) := by
  by_contra! hno
  apply h.not_ge
  refine iSup_le fun S => iSup_le fun hS => window_limit d r hr S c hc ?_
  intro ε hε
  filter_upwards [eventually_gt_atTop T] with R hR
  intro s hs
  have hss : Separated r (s : Set (Space d)) := by
    intro x hx y hy hxy
    exact hS (hs hx).1 (hs hy).1 hxy
  refine (hno R s hR hss (fun _ hx => (hs hx).2)).trans ?_
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  exact le_mul_of_one_le_right hc.le (by simpa using hε.le)


theorem equality_windows (d : ℕ) (r : ℝ) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r))
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (T : ℝ) :
    ∃ (R : ℝ) (s : Finset (Space d)), T < R ∧ Separated r (s : Set (Space d)) ∧
      (∀ x ∈ s, x ∈ Metric.ball (0 : Space d) R) ∧
      (1 - ε) * LP d r * (volume (Metric.ball (0 : Space d) (R+r))).toReal < (s.card : ℝ) := by
  have hL := lp_pos d hr
  apply near_windows d r _ hr (mul_pos (sub_pos.mpr hε') hL) _ T
  rw [he, ENNReal.ofReal_lt_ofReal_iff hL]
  exact mul_lt_of_lt_one_left hL (sub_lt_self _ hε)

#print axioms near_windows
#print axioms equality_windows

end Sharpness.Packing
