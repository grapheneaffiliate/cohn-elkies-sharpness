import Sharpness.CEQuiet

/-! Dense samples with a freely chosen additive margin and a small spectral error. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Filter MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r R η : ℝ}

private theorem padded_bound {N V A E I W : ℝ}
    (hp : 0 < η) (hu : η ≤ 1/4) (hV : 0 ≤ V) (hN : 0 ≤ N)
    (hA : A < 1+η) (hv : (1-η)*V < N)
    (he : 0 ≤ N*A-E) (hi : N ≤ I) (hw : W ≤ V*(1+η)) :
    E - 2*1*I + 1^2 * W < 5*η*N := by
  have hx : 1+η ≤ (1+4*η)*(1-η) := by
    linarith only [mul_nonneg hp.le (show 0 ≤ 2-4*η by linarith)]
  have hy := mul_lt_mul_of_pos_left hv (show 0 < 1+4*η by positivity)
  linarith only [he,hi,hw,mul_le_mul_of_nonneg_left hA.le hN,
    mul_le_mul_of_nonneg_left hx hV,hy]

theorem padded_background (hd : 0 < d) (hr : 0 < r) (hR : 0 < R)
    (hl : LP d r = 1) {U : Set (Space d)} (hU : DenseWindows r U)
    (hp : 0 < η) (hu : η ≤ 1/4) {f : 𝓢(Space d, ℂ)} (hf : Feasible f r)
    (hn : (𝓕 f 0).re = 1) (hc : (f 0).re < 1+η) :
    ∃ T : ℝ, ∃ s : Finset (Space d), (s : Set (Space d)) ⊆ U ∧
      (∀ x ∈ s, x ∈ ball 0 T) ∧ (1-η)*vol d (T+2*R+R) < s.card ∧
      (∫ w, spectralIntegrand f s (ball 0 (T+2*R+r)) 1 w) < 5*η*s.card := by
  have hpad := volume_padding d (3*R+r) (by positivity)
    (by linarith : 0 < 1-η) (by linarith : 1-η < 1-η/2)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hpad.and (bulk d hd r hf η hp))
  obtain ⟨T,s,hT,hsu,hsep,hb,hv⟩ := hU (η/2) (by positivity) (by linarith) M
  rw [hl,mul_one] at hv
  have hdense := (hM T hT.le).1.trans ((mul_le_mul_of_nonneg_left
    (vol_mono d (show T ≤ T+r by linarith)) (by linarith : 0 ≤ 1-η/2)).trans_lt hv)
  have hlow (t : ℝ) (ht : t ≤ T+(3*R+r)) : (1-η)*vol d t < s.card :=
    (mul_le_mul_of_nonneg_left (vol_mono d ht) (by linarith : 0 ≤ 1-η)).trans_lt hdense
  refine ⟨T,s,hsu,hb,hlow _ (by linarith),?_⟩
  have hi := cross_window hf (T+2*R) s
    (fun x hx => ball_subset_ball (by linarith : T ≤ T+2*R) (hb x hx))
  have hw := (hM (T+2*R+r) (by linarith)).2
  rw [hn,mul_one] at hi
  rw [hn] at hw
  unfold spectralIntegrand
  rw [← spectral_energy d r hf s _ measurableSet_ball measure_ball_lt_top.ne 1]
  exact padded_bound hp hu ENNReal.toReal_nonneg (Nat.cast_nonneg _) hc
    (hlow _ (by linarith)) (off_diagonal hf hsep) hi hw

#print axioms padded_background
end Sharpness.Packing
