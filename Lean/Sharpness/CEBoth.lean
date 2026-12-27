import Sharpness.CETight

/-! Simultaneous restrictions on distances and frequencies. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory Filter Metric
open scoped FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ} {f : 𝓢(Space d, ℂ)}

def remainder (f : 𝓢(Space d, ℂ)) (s : Finset (Space d)) (B : Set (Space d)) : ℝ :=
  (∑ x ∈ s, ∑ y ∈ s, (f (x-y)).re) -
    2*cost f*(∑ x ∈ s, ∫ y in B, (f (x-y)).re) +
    (cost f)^2 * (∫ x in B, ∫ y in B, (f (x-y)).re)

private theorem add_remainder (N A H E I W V ε : ℝ) (hA : 0 < A) (hH : 0 < H)
    (hi : N*H ≤ I) (hw : W ≤ V * (H + ε*H)) :
    N*A + (N*A-E + (E - 2*(A/H)*I + (A/H)^2*W)) ≤ A * (A/H * (1+ε) * V) := by
  have ht := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*(A/H) by positivity)
  have hw' := mul_le_mul_of_nonneg_left hw (sq_nonneg (A/H))
  have h₁ : 2*(A/H)*(N*H) = 2*(N*A) := by field_simp
  have h₂ : (A/H)^2*(V*(H+ε*H)) = A*(A/H*(1+ε)*V) := by field_simp
  linarith only [ht, hw', h₁, h₂]

def DenseWindows (r : ℝ) (U : Set (Space d)) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∀ T : ℝ, ∃ R : ℝ, ∃ s : Finset (Space d),
    T < R ∧ (s : Set (Space d)) ⊆ U ∧ Separated r (s : Set (Space d)) ∧
      (∀ x ∈ s, x ∈ ball (0 : Space d) R) ∧
      (1-η)*LP d r * vol d (R+r) < s.card

theorem global_windows (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) : DenseWindows r (Set.univ : Set (Space d)) := by
  intro η hp hu T
  obtain ⟨R,s,hT,h⟩ := equality_windows d r hr he η hp hu T
  exact ⟨R,s,hT,Set.subset_univ _,h⟩

theorem within_windows (hr : 0 < r) {U : Set (Space d)} (hs : Separated r U)
    (he : upper U = ENNReal.ofReal (LP d r)) : DenseWindows r U := by
  intro η hp hu T
  let c := (1-η)*LP d r
  have hc : 0 < c := mul_pos (sub_pos.mpr hu) (lp_pos _ hr)
  have hg : ENNReal.ofReal c < upper U := by
    rw [he, ENNReal.ofReal_lt_ofReal_iff (lp_pos d hr)]
    exact mul_lt_of_lt_one_left (lp_pos d hr) (sub_lt_self _ hp)
  by_contra! h
  apply hg.not_ge
  refine window_limit d r hr U c hc ?_
  intro ε hε
  filter_upwards [eventually_gt_atTop T] with R hR
  intro s hsub
  have hU : (s : Set (Space d)) ⊆ U := fun _ hx => (hsub hx).1
  have hsep : Separated r (s : Set (Space d)) :=
    fun _ hx _ hy ne => hs (hU hx) (hU hy) ne
  refine (h R s hR hU hsep (fun _ hx => (hsub hx).2)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (by simpa using hε.le))
    ENNReal.toReal_nonneg


theorem remainder_fourier (hf : Feasible f r) (s : Finset (Space d)) (R : ℝ) :
    remainder f s (ball 0 R) =
      ∫ w, spectralIntegrand f s (ball 0 R) (cost f) w :=
  spectral_energy d r hf s _ measurableSet_ball measure_ball_lt_top.ne (cost f)

def Joint (r : ℝ) (U : Set (Space d)) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∃ f : 𝓢(Space d, ℂ), Feasible f r ∧
    cost f < (1+η)*LP d r ∧ ∀ T : ℝ, ∃ R : ℝ, ∃ s : Finset (Space d),
    T < R ∧ (s : Set (Space d)) ⊆ U ∧ Separated r (s : Set (Space d)) ∧
    (∀ x ∈ s, x ∈ ball (0 : Space d) R) ∧ (1-η)*LP d r * vol d (R+r) < s.card ∧
    0 ≤ defect f s ∧ 0 ≤ remainder f s (ball 0 (R+r)) ∧
    defect f s + remainder f s (ball 0 (R+r)) < 5*η*s.card*(f 0).re

theorem joint (hd : 0 < d) (hr : 0 < r) {U : Set (Space d)}
    (w : DenseWindows r U) : Joint r U := by
  intro η hη hu
  obtain ⟨f,hf,hc⟩ := near_test d hr hη
  refine ⟨f,hf,hc,?_⟩
  intro T
  obtain ⟨M,hM⟩ := eventually_atTop.1 (bulk d hd r hf (η*(𝓕 f 0).re) (mul_pos hη hf.pos))
  obtain ⟨R,s,hR,hsu,hsep,hb,hn⟩ := w η hη (by linarith) (max T (M-r))
  obtain ⟨ht, hm⟩ := max_lt_iff.mp hR
  refine ⟨R,s,ht,hsu,hsep,hb,hn,off_diagonal hf hsep,
    energy d r hf s _ measurableSet_ball measure_ball_lt_top.ne (cost f), ?_⟩
  exact loss_algebra hη hu ENNReal.toReal_nonneg (lp_pos d hr) hf.first_pos hc hn
    (add_remainder _ _ _ _ _ _ _ _ hf.first_pos hf.pos
      (cross_window hf R s hb) (hM (R+r) (by linarith)))

theorem joint_of_upper (hd : 0 < d) (hr : 0 < r) {U : Set (Space d)} (hs : Separated r U)
    (he : upper U = ENNReal.ofReal (LP d r)) : Joint r U :=
  joint hd hr (within_windows hr hs he)

#print axioms global_windows
#print axioms within_windows
#print axioms remainder_fourier
#print axioms joint
#print axioms joint_of_upper

end Sharpness.Packing
