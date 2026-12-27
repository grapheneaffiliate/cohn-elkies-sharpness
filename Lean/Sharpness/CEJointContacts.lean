import Sharpness.CEContactFamily

/-! The spectral and local conclusions can be imposed on the same finite sample. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Metric Filter MeasureTheory
open scoped FourierTransform SchwartzMap
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r η : ℝ} {f : Space d → ℂ}

private theorem sample_bound {N V A E I W : ℝ}
    (hp : 0 < η) (hu : η ≤ 1/4) (hV : 0 ≤ V) (hN : 0 ≤ N)
    (hA : A < 1+η) (hv : (1-η)*V < N)
    (he : 0 ≤ N*A-E) (hi : N ≤ I) (hw : W ≤ V*(1+η)) :
    E - 2*1*I + 1^2 * W < 5*η*N := by
  have hx : 1+η ≤ (1+4*η)*(1-η) := by
    linarith only [mul_nonneg hp.le (show 0 ≤ 2-4*η by linarith)]
  have hy := mul_lt_mul_of_pos_left hv (show 0 < 1+4*η by positivity)
  linarith only [he,hi,hw,mul_le_mul_of_nonneg_left hA.le hN,
    mul_le_mul_of_nonneg_left hx hV,hy]


def JointContacts (r : ℝ) (f : Space d → ℂ) : Prop :=
  ∀ K : Set (Space d), IsCompact K → K.Nonempty → (∀ w ∈ K, 0 < (𝓕 f w).re) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∃ s : Finset (Space d),
    ContactPatch r R (31/32) f s ∧ (1-ε)*vol d (R+1+r) < s.card ∧
    (∫ w in K, rawSpectral s (R+1+r) w) < ε*s.card

theorem joint_contacts (hd : 0 < d) (hr : 0 < r) (hf : IntegrableOptimizer r f)
    (ha : ApproxOptimizer r f) (hc' : ContactFamily r f) : JointContacts r f := by
  intro K hK hne hk ε hε
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne hf.contHat.re.continuousOn
  let b := (𝓕 f x).re/2
  have hb : 0 < b := half_pos (hk x hx)
  let η := min (min (1/4) ε) (min b (ε*b/5))
  have hp : 0 < η := by unfold η; positivity
  have hu : η ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη : η ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hηb : η ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : η ≤ ε*b/5 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g,hg,hn,hc,hhat⟩ := ha _ hp
  have hlow (w) (hw : w ∈ K) : b ≤ (𝓕 g w).re := by
    have h := hhat w
    rw [dist_comm,dist_eq_norm] at h
    have h' := Complex.re_le_norm (𝓕 f w - 𝓕 g w)
    rw [Complex.sub_re] at h'
    have hm : 2*b ≤ (𝓕 f w).re := by
      rw [show 2*b = (𝓕 f x).re by unfold b;ring]
      exact hmin hw
    linarith
  let a := max (31/32) (1-η/2)
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 31/32) (le_max_left _ _)
  have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
  have hpad := volume_padding d (1+r) (by positivity)
    (by linarith : 0 < 1-η) (by linarith : 1-η < 1-η/2)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (bulk d hd r hg η hp)
  filter_upwards [hpad,eventually_gt_atTop M,eventually_gt_atTop (0:ℝ)] with R hpad' hM' hR
  obtain ⟨s,hs⟩ := hc' R a hR ha0 ha1
  have hcard : (1-η)*vol d (R+1+r) < s.card := by
    rw [add_assoc]
    exact hpad'.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _)
      ENNReal.toReal_nonneg).trans_lt hs.many)
  have hwt : (∫ w, spectralIntegrand g s (ball 0 (R+1+r)) 1 w) < 5*η*s.card := by
    have hi := cross_window hg (R+1) s
      (fun x hx => closedBall_subset_ball (by linarith : R < R+1) (hs.enclosed x hx))
    have hw := hM (R+1+r) (by linarith)
    rw [hn,mul_one] at hi
    rw [hn] at hw
    unfold spectralIntegrand
    rw [← spectral_energy d r hg s _ measurableSet_ball measure_ball_lt_top.ne 1]
    exact sample_bound hp hu ENNReal.toReal_nonneg (Nat.cast_nonneg _) hc
      hcard (off_diagonal hg hs.sep) hi hw
  have ht := (raw_spectral_le hg hb s (R+1+r) hK hlow).2
  refine ⟨s,⟨hs.enclosed,?_,hs.sep,hs.persist,hs.zeros,hs.lower,hs.cover,hs.surrounds⟩,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg).trans_lt hs.many
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hη 1) ENNReal.toReal_nonneg).trans_lt hcard
  apply lt_of_mul_lt_mul_left _ hb.le
  refine (ht.trans_lt hwt).trans_le ?_
  have hh := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) s.card)
  linarith only [hh]

#print axioms joint_contacts
end Sharpness.Packing
