import Sharpness.Density

/-!
# A finite upper bound for the uniform zero density

No assumption of finite optimal decay is used. The tilt here makes
the global upper bound rotationally invariant, and the disk center
may be any point where the function is nonzero.
-/

set_option autoImplicit false
open Metric Real Set

namespace Sharpness

theorem LowerDensity.nonzero {F : ℂ → ℂ} {δ : ℝ} (h : LowerDensity F δ) (hδ : 0 < δ) :
    ∃ c, F c ≠ 0 := by
  by_contra! hn
  obtain ⟨a, ha, ha'⟩ := exists_between hδ
  obtain ⟨L, hL, hc⟩ := h a ha ha'
  have hz := hc L L le_rfl le_rfl
  have he : F = fun _ => 0 := funext hn
  have hzero : positiveCount F L L = 0 := by simp [positiveCount, mass, he]
  exact (show 0 < 2 * a * L by positivity).not_ge (hz.trans_eq hzero)

theorem count_subdisk {F : ℂ → ℂ} (hf : Differentiable ℂ F) (c : ℂ) {r x : ℝ}
    (hx : 0 ≤ x) (h : 2 * x + ‖c‖ ≤ r) :
    positiveCount F x x ≤ ∑ᶠ z, mass F c r z := by
  apply (positiveCount_le hf x x).trans
  refine finsum_le_finsum (mass_finite _ _ _) (mass_finite _ _ _) ?_
  intro z
  rcases eq_or_ne (mass F x x z) 0 with hz | hz
  · rw [hz]
    exact mass_nonneg hf _ _ _
  have hi := mass_mem hz
  apply le_of_eq (mass_same hf hi _)
  have hdist : dist z (x : ℂ) ≤ x := by simpa [mem_closedBall, abs_of_nonneg hx] using hi
  have hdist' : dist (x : ℂ) c ≤ x + ‖c‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] using
      (dist_le_norm_add_norm (x : ℂ) c)
  rw [mem_closedBall]
  apply le_trans (dist_triangle z (x : ℂ) c)
  linarith only [hdist, hdist', h, le_abs_self r]

theorem centered_lower {F : ℂ → ℂ} (hf : Differentiable ℂ F) (c : ℂ)
    {δ a : ℝ} (hd : LowerDensity F δ) (ha : 0 < a) (ha' : a < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ r : ℝ, L ≤ r → a * r ≤ ∑ᶠ z, mass F c r z := by
  obtain ⟨b, hab, hb⟩ := exists_between ha'
  obtain ⟨l, hl, count⟩ := hd b (ha.trans hab) hb
  let L := max (2*l + ‖c‖) (b * ‖c‖ / (b - a))
  refine ⟨L, (show 0 < 2*l + ‖c‖ by positivity).trans_le (le_max_left _ _), ?_⟩
  intro r hr
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  let x := (r - ‖c‖) / 2
  have hx : l ≤ x := by dsimp [x]; linarith only [hr₁]
  have hx' : 2 * x + ‖c‖ ≤ r := by dsimp [x]; linarith
  apply le_trans _ (count_subdisk hf c (hl.trans_le hx).le hx')
  apply le_trans _ (count x x hx le_rfl)
  dsimp [x]
  linarith only [(div_le_iff₀ (sub_pos.mpr hab)).mp hr₂]

theorem jensen_global {F : ℂ → ℂ} (hf : Differentiable ℂ F) (c : ℂ)
    {m M : ℝ} (hm : 0 < m) (hM : 1 ≤ M)
    (h : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (m * (‖z‖ - z.re))) {R : ℝ} (hR : 0 < R) :
    Real.circleAverage (fun z => Real.log ‖tilt F m z‖) c R ≤
      Real.log M + m * (R + ‖c‖) := by
  have hM' := zero_lt_one.trans_le hM
  let B := M * Real.exp (m * (R + ‖c‖))
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le hM (Real.one_le_exp (by positivity))
  have ha := analytic_on (differentiable_tilt hf m) (closedBall c |R|)
  have he : Real.log B = Real.log M + m * (R + ‖c‖) := by
    rw [show B = M * _ from rfl, Real.log_mul hM'.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [← he]
  refine Real.circleAverage_mono_on_of_le_circle
    (ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm ?_
  intro z hz
  rcases eq_zero_or_norm_pos (tilt F m z) with hz0 | hz0
  · simpa [hz0] using Real.log_nonneg hb
  apply Real.log_le_log hz0
  rw [mem_sphere, abs_of_pos hR] at hz
  have hn : ‖z‖ ≤ R + ‖c‖ := by
    simpa [hz] using (dist_triangle z c (0:ℂ))
  rw [norm_tilt]
  apply (mul_le_mul_of_nonneg_right (h z) (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hn hm.le])) hM'.le

theorem density_le_type {F : ℂ → ℂ} {C δ : ℝ} (hf : Differentiable ℂ F)
    (hc : 0 ≤ C) (g : Envelope F C) (d : LowerDensity F δ) : δ ≤ C := by
  by_contra! h
  obtain ⟨m, hm, hm'⟩ := exists_between h
  obtain ⟨b, hb, hb'⟩ := exists_between hm'
  obtain ⟨a, ha, ha'⟩ := exists_between hb'
  have hm0 := hc.trans_lt hm
  have hb0 := hm0.trans hb
  obtain ⟨c, hF⟩ := d.nonzero (hc.trans_lt h)
  have ht : tilt F m c ≠ 0 := mul_ne_zero hF (Complex.exp_ne_zero _)
  obtain ⟨M, hM, bound⟩ := g m hm
  obtain ⟨L, hL, count⟩ := centered_lower hf c d (hb0.trans ha) ha'
  let A := Real.log M + m * ‖c‖ - Real.log ‖tilt F m c‖ + b * L
  obtain ⟨R, hr⟩ := exists_gt (max L (A / (b - m)))
  obtain ⟨hLR, hAR⟩ := max_lt_iff.mp hr
  have low := jensen_lower (differentiable_tilt hf m) ht hL
    (half_pos hb0) (div_lt_div_of_pos_right ha (by norm_num : (0:ℝ) < 2)) hLR.le (fun r h₁ _ => by
      rw [mass_tilt hf, show 2 * (a / 2) = a by ring]
      exact count r h₁)
  have high := jensen_global hf c hm0 hM bound (hL.trans hLR)
  have haR := (div_lt_iff₀ (sub_pos.mpr hb)).mp hAR
  unfold A at haR
  linarith only [low, high, haR]

end Sharpness

#print axioms Sharpness.count_subdisk
#print axioms Sharpness.centered_lower
#print axioms Sharpness.jensen_global
#print axioms Sharpness.density_le_type
