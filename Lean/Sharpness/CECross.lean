import Sharpness.Packing

/-!
# Finite-window comparisons and positivity of the infimum
-/

set_option autoImplicit false
open MeasureTheory Filter
open scoped FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass

variable {d : ℕ} {r : ℝ} {f : 𝓢(Space d, ℂ)}

theorem integral_re_zero (f : 𝓢(Space d, ℂ)) :
    (∫ x, (f x).re) = (𝓕 f 0).re := by
  rw [← integral_at_zero]
  exact integral_re f.integrable

theorem majorant (hf : Feasible f r) (x : Space d) : ‖f x‖ ≤ (f 0).re := by
  let g : 𝓢(Space d, ℂ) := 𝓕 f
  have hx := Real.norm_fourier_le_integral_norm (g : Space d → ℂ) x
  unfold g at hx
  rw [← SchwartzMap.fourier_coe, fourier_square hf.radial] at hx
  have he (y : Space d) : ‖𝓕 f y‖ = (𝓕 f y).re := by
    have hc : ((𝓕 f y).re : ℂ) = 𝓕 f y := by
      simpa [hf.realHat] using Complex.re_add_im (𝓕 f y)
    conv_lhs => rw [← hc, Complex.norm_of_nonneg (hf.nonneg _)]
  simp only [he] at hx
  rwa [integral_re_zero, fourier_square hf.radial] at hx

theorem cross_point (hf : Feasible f r) (x : Space d) (B : Set (Space d))
    (hb : MeasurableSet B) (hc : ∀ y ∉ B, r ≤ dist x y) :
    (𝓕 f 0).re ≤ ∫ y in B, (f (x-y)).re := by
  have hi : Integrable (fun y => (f (x-y)).re) volume :=
    (f.integrable (μ := volume)).re.comp_sub_left x
  have h : (∫ y in Bᶜ, (f (x-y)).re) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem hb.compl] with y hy
    exact hf.tail _ (by rw [← dist_eq_norm_sub]; exact hc y hy)
  rw [setIntegral_compl hb hi, integral_sub_left_eq_self (fun y => (f y).re),
    integral_re_zero] at h
  exact sub_nonpos.mp h

theorem cross_window (hf : Feasible f r) (R : ℝ) (s : Finset (Space d))
    (hs : ∀ x ∈ s, x ∈ Metric.ball (0 : Space d) R) :
    (s.card : ℝ) * (𝓕 f 0).re ≤
      ∑ x ∈ s, ∫ y in Metric.ball (0 : Space d) (R+r), (f (x-y)).re := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => cross_point hf x _ measurableSet_ball ?_
  intro y hy
  have hy' := not_lt.mp (mt Metric.mem_ball.mpr hy)
  have hx' := Metric.mem_ball.mp (hs x hx)
  linarith [dist_triangle y x 0,dist_comm x y]

theorem ratio_volume (hf : Feasible f r) :
    (𝓕 f 0).re ≤ (volume (Metric.ball (0 : Space d) r)).toReal * (f 0).re := by
  have ht := cross_point hf 0 (Metric.ball 0 r) measurableSet_ball (by
    intro y hy
    rwa [dist_comm, ← not_lt, ← Metric.mem_ball])
  have hi : Integrable (fun y => (f (0-y)).re) volume :=
    (f.integrable (μ := volume)).re.comp_sub_left 0
  have h := ht.trans (setIntegral_mono_on (g:=fun _ => (f 0).re)
    hi.integrableOn (integrableOn_const measure_ball_lt_top.ne)
    measurableSet_ball fun y _ => (Complex.re_le_norm _).trans (majorant hf _))
  rwa [setIntegral_const, smul_eq_mul] at h

theorem lp_pos (d : ℕ) {r : ℝ} (hr : 0 < r) : 0 < LP d r := by
  let V := (volume (Metric.ball (0 : Space d) r)).toReal
  have hv : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne'
    measure_ball_lt_top.ne
  apply lt_of_lt_of_le (one_div_pos.mpr hv)
  apply le_csInf (Ratios_nonempty (Space d) hr)
  rintro _ ⟨f,hf,rfl⟩
  rw [div_le_div_iff₀ hv hf.pos, one_mul, mul_comm]
  exact ratio_volume hf

def defect (f : 𝓢(Space d, ℂ)) (s : Finset (Space d)) : ℝ :=
  s.card * (f 0).re - ∑ x ∈ s, ∑ y ∈ s, (f (x-y)).re

theorem off_diagonal (hf : Feasible f r) {s : Finset (Space d)}
    (hs : Separated r (s : Set (Space d))) :
    0 ≤ defect f s := by
  unfold defect
  rw [sub_nonneg, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x hx
  calc
    _ ≤ ∑ y ∈ s, if x = y then (f 0).re else 0 := by
      refine Finset.sum_le_sum fun y hy => ?_
      split
      · rename_i h
        simp [h]
      · rename_i h
        exact hf.tail _ (by rw [← dist_eq_norm_sub]; exact hs hx hy h)
    _ = _ := by simp [hx]

theorem deficit_algebra (N A H E I W V ε : ℝ) (hA : 0 < A) (hH : 0 < H)
    (hen : 0 ≤ E - 2*(A/H)*I + (A/H)^2 * W)
    (hi : N*H ≤ I) (hw : W ≤ V * (H + ε*H)) :
    N*A + (N*A-E) ≤ A * (A/H * (1+ε) * V) := by
  have h := (mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*(A/H) by positivity))
  have h' := mul_le_mul_of_nonneg_left hw (sq_nonneg (A/H))
  have hu : 2*(A/H)*(N*H) ≤ E + (A/H)^2*(V*(H+ε*H)) := by linarith only [hen,h,h']
  field_simp at hu ⊢
  linarith

/-- Exact sum of all off-diagonal losses, zeroing out the diagonal. -/
def loss (f : 𝓢(Space d, ℂ)) (x y : Space d) : ℝ :=
  if x=y then 0 else -(f (x-y)).re

theorem loss_nonneg (hf : Feasible f r) {s : Finset (Space d)}
    (hs : Separated r (s : Set (Space d))) (x y : Space d)
    (hx : x ∈ s) (hy : y ∈ s) : 0 ≤ loss f x y := by
  unfold loss
  split
  · exact le_rfl
  · rename_i hn
    exact neg_nonneg.mpr (hf.tail _ (by rw [← dist_eq_norm_sub]; exact hs hx hy hn))

theorem defect_eq (f : 𝓢(Space d, ℂ)) (s : Finset (Space d)) :
    defect f s = ∑ x ∈ s, ∑ y ∈ s, loss f x y := by
  rw [defect, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have aux : (f 0).re = ∑ y ∈ s, if x = y then (f 0).re else 0 := by simp [hx]
  rw [aux, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x=y <;> simp [loss,h]

#print axioms integral_re_zero
#print axioms majorant
#print axioms cross_point
#print axioms cross_window
#print axioms ratio_volume
#print axioms lp_pos
#print axioms off_diagonal
#print axioms deficit_algebra
#print axioms loss_nonneg
#print axioms defect_eq

end Sharpness.Packing
