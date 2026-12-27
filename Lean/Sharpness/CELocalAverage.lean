import Sharpness.CEWindow

/-!
# A dense subwindow by averaging over ball centers
-/

set_option autoImplicit false
open MeasureTheory Metric
namespace Sharpness.Packing

variable {d : ℕ} {T R c : ℝ} {s : Finset (Space d)}

theorem local_average_any (hs : ∀ x ∈ s, x ∈ ball (0 : Space d) T)
    (h : c * vol d (T+R) < s.card * vol d R) :
    ∃ (z : Space d) (t : Finset (Space d)), t ⊆ s ∧
      (∀ x ∈ t, x ∈ ball z R) ∧ c < t.card := by
  classical
  let B := ball (0 : Space d) (T+R)
  let f (x : Space d) := (ball x R).indicator (fun _ => (1:ℝ))
  have hB : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hi (x : Space d) (_ : x ∈ s) : IntegrableOn (f x) B volume :=
    (integrableOn_const hB).indicator measurableSet_ball
  have he (x : Space d) (hx : x ∈ s) : (∫ z in B, f x z) = vol d R := by
    have hsub : ball x R ⊆ B :=
      ball_subset_ball' (by rw [add_comm R]; exact add_le_add_left (mem_ball.mp (hs x hx)).le _)
    unfold f
    rw [setIntegral_indicator measurableSet_ball, Set.inter_eq_right.mpr hsub,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.addHaar_ball_center]
    rfl
  by_contra! hnone
  have hu (z : Space d) : ∑ x ∈ s, f x z ≤ c := by
    let t := s.filter (fun x => z ∈ ball x R)
    have ht : ∀ x ∈ t, x ∈ ball z R := by
      intro x hx
      rw [mem_ball, dist_comm]
      exact (Finset.mem_filter.mp hx).2
    have ht' := hnone z t (Finset.filter_subset _ _) ht
    simpa [f,Set.indicator,← Finset.sum_filter,t] using ht'
  have hsum : IntegrableOn (fun z => ∑ x ∈ s, f x z) B volume :=
    integrable_finsetSum _ hi
  have hle := setIntegral_mono_on hsum (integrableOn_const (C := c) hB)
    measurableSet_ball (fun z _ => hu z)
  rw [integral_finsetSum s hi, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul,
    setIntegral_const, smul_eq_mul, mul_comm _ c] at hle
  exact h.not_ge hle

theorem local_average (hs : ∀ x ∈ s, x ∈ ball (0 : Space d) T)
    (_hR : 0 < R) (_hT : 0 < T) (_hc : 0 ≤ c)
    (h : c * vol d (T+R) < s.card * vol d R) :
    ∃ (z : Space d) (t : Finset (Space d)), t ⊆ s ∧
      (∀ x ∈ t, x ∈ ball z R) ∧ c < t.card :=
  local_average_any hs h

#print axioms local_average_any
#print axioms local_average

end Sharpness.Packing
