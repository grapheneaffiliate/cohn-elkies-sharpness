import Sharpness.CESpectralTail

/-! A fixed unit background for the spectral remainder of a normalized test. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Metric Filter MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Sharpness.Packing
open HalfMass

private theorem one_bound {η N V A E I W : ℝ}
    (hp : 0 < η) (hu : η ≤ 1/4) (hV : 0 ≤ V) (hN : 0 ≤ N)
    (hA : A < 1+η) (hv : (1-η)*V < N)
    (he : 0 ≤ N*A-E) (hi : N ≤ I) (hw : W ≤ V*(1+η)) :
    E - 2*1*I + 1^2 * W < 5*η*N := by
  have hx : 1+η ≤ (1+4*η)*(1-η) := by
    linarith only [mul_nonneg hp.le (show 0 ≤ 2-4*η by linarith)]
  have hy := mul_lt_mul_of_pos_left hv (show 0 < 1+4*η by positivity)
  linarith only [he,hi,hw,mul_le_mul_of_nonneg_left hA.le hN,
    mul_le_mul_of_nonneg_left hx hV,hy]

theorem one_background {d : ℕ} {r η : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hl : LP d r = 1) {U : Set (Space d)} (hU : DenseWindows r U)
    (hp : 0 < η) (hu : η ≤ 1/4) {f : 𝓢(Space d, ℂ)} (hf : Feasible f r)
    (hn : (𝓕 f 0).re = 1) (hc : (f 0).re < 1+η) (T : ℝ) :
    ∃ R : ℝ, ∃ s : Finset (Space d), T < R ∧ (s : Set (Space d)) ⊆ U ∧
      (∀ x ∈ s, x ∈ ball 0 R) ∧ (1-η)*vol d (R+r) < s.card ∧
      (∫ w, spectralIntegrand f s (ball 0 (R+r)) 1 w) < 5*η*s.card := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (bulk d hd r hf η hp)
  obtain ⟨R,s,hR,hsu,hsep,hb,hv⟩ := hU η hp (by linarith) (max T M)
  obtain ⟨ht,hm⟩ := max_lt_iff.mp hR
  rw [hl,mul_one] at hv
  refine ⟨R,s,ht,hsu,hb,hv,?_⟩
  have hi := cross_window hf R s hb
  have hw := hM (R+r) (hm.le.trans (le_add_of_nonneg_right hr.le))
  rw [hn,mul_one] at hi
  rw [hn] at hw
  unfold spectralIntegrand
  rw [← spectral_energy d r hf s _ measurableSet_ball measure_ball_lt_top.ne 1]
  exact one_bound hp hu ENNReal.toReal_nonneg (Nat.cast_nonneg _) hc hv
    (off_diagonal hf hsep) hi hw

#print axioms one_background
end Sharpness.Packing
