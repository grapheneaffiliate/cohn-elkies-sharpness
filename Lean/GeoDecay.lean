import GeoAction

/-! Decay of the angular wave and its first derivative. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

theorem ell_nn (hd : 5 ≤ d) : 0 ≤ ell d := by
  have h : (5:ℝ) ≤ d := by exact_mod_cast hd
  unfold ell ν
  exact mul_nonneg (by linarith) (by linarith)

theorem Dpos (hd : 5 ≤ d) {t : ℝ} (ht : d+1 ≤ t) : 0 < D d t := by
  have h : (5:ℝ) ≤ d := by exact_mod_cast hd
  unfold D ell ν
  nlinarith [sq_nonneg ((d:ℝ)-5), mul_nonneg (show 0 ≤ t-(d+1:ℝ) by linarith)
    (show 0 ≤ t+(d+1:ℝ) by linarith)]

theorem action_le (hd : 5 ≤ d) (i : Fin d) {t : ℝ} (ht : d+1 ≤ t) :
    action (frame d i) t ≤ action (frame d i) (d+1) := by
  have diff (x : ℝ) (hx : x ∈ Set.Ici ((d:ℝ)+1)) := daction i
    (lt_of_lt_of_le (by positivity) (Set.mem_Ici.mp hx)) (Dpos hd hx)
  have h : AntitoneOn (action (frame d i)) (Set.Ici ((d:ℝ)+1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (diff x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (diff x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hp : 0 < x := lt_of_lt_of_le (by positivity) (Set.mem_Ici.mp hx')
      rw [(diff x hx').deriv]
      have hl := ell_nn hd
      have hq := Dpos hd hx'
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold A;positivity)) (by positivity)
  exact h (Set.mem_Ici.mpr le_rfl) ht ht

theorem decay_wave (hd : 5 ≤ d) (i : Fin d) {t : ℝ} (ht : d+1 ≤ t) :
    A d t * wave (frame d i) t ^ 2 ≤ action (frame d i) (d+1) := by
  have ht' : 0 < t := by linarith
  have hq := Dpos hd ht
  have hA : 0 ≤ A d t := by unfold A;positivity
  refine le_trans ?_ (action_le hd i ht)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hA

theorem decay_J (hd : 5 ≤ d) (i : Fin d) {t : ℝ} (ht : d+1 ≤ t) :
    A d t * (J (frame d i) t)^2 ≤ action (frame d i) (d+1) * t^2 := by
  have ht' : 0 < t := by linarith
  have hq := Dpos hd ht
  have hA : 0 ≤ A d t := by unfold A;positivity
  have h : A d t * J (frame d i) t ^ 2 / D d t ≤ action (frame d i) (d+1) := by
    rw [mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hA)
      (action_le hd i ht)
  exact ((div_le_iff₀ hq).mp h).trans (mul_le_mul_of_nonneg_left
    (by rw [D,sq]; exact sub_le_self _ (ell_nn hd)) (le_trans (by positivity) h))

#print axioms decay_wave
#print axioms decay_J
end Sharpness.Packing.Angular
