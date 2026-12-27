import LpoSmooth

/-! Smoothing widens the sign radius by t and changes the origin value by its local oscillation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

theorem smoothed_bound (hf : Test r f) (ho : Outside R f)
    (ha : IsRadial f) (ht : 0 < t) (a : ℝ)
    (hnear : ∀ y, ‖y‖ < t → (f (-y)).re ≤ a) :
    LP d (r+t) * (𝓕 f 0).re ≤ a := by
  obtain ⟨u,hu,hu0,hp,_⟩ := smoothing_kernel (d:=d) ht
  obtain ⟨g,hg,hhat,hre,him⟩ := smooth_compact hf ho u hu hp
  have hhat0 : (𝓕 g 0).re = (𝓕 f 0).re := by
    rw [hhat,Complex.mul_re,hu0,one_mul,hu.realHat,zero_mul,sub_zero]
  have hint (x : Space d) : Integrable (fun y => (u y).re * (f (x-y)).re) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have hc := hf.cont
      fun_prop
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) t)
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    apply le_of_not_gt
    intro h
    apply hy
    change (u y).re * (f (x-y)).re = 0
    rw [Cutoff_outside hu hp y h.le,Complex.zero_re,zero_mul]
  have hprop : Feasible g (r+t) := by
    have hrg : IsRadial (𝓕 (g : Space d → ℂ)) := by
      intro x y h
      change 𝓕 g x = 𝓕 g y
      rw [hhat,hhat]
      exact congrArg₂ (· * ·) (radial_fourier hu.radial h) (radial_fourier ha h)
    refine ⟨?_,him,?_,by rw [hhat0]; exact hf.pos,?_,?_⟩
    · intro x y hxy
      have heq := g.continuous.fourierInv_fourier_eq g.integrable ((𝓕 g).integrable (μ:=volume))
      rw [← heq,Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg]
      apply radial_fourier hrg
      change ‖-x‖ = ‖-y‖
      rw [norm_neg,norm_neg]
      exact hxy
    · intro w
      rw [hhat,Complex.mul_im,hu.realHat,hf.spectrum,mul_zero,zero_mul,add_zero]
    · intro w
      rw [hhat,Complex.mul_re,hu.realHat,zero_mul,sub_zero]
      exact mul_nonneg (hu.nonneg _) (hf.nonneg _)
    intro x hx
    rw [hre]
    apply integral_nonpos
    intro y
    change (u y).re * (f (x-y)).re ≤ 0
    rcases le_or_gt t ‖y‖ with hy|hy
    · rw [Cutoff_outside hu hp y hy,Complex.zero_re,zero_mul]
    have hh : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by simpa using norm_add_le (x-y) y
    exact mul_nonpos_of_nonneg_of_nonpos (hp y) (hf.tail _ (by linarith))
  rw [← hhat0]
  refine (origin_ratio hprop).trans ?_
  rw [hre]
  have hi : Integrable (fun y => (u y).re) := (u.integrable (μ:=volume)).re
  have hm : (∫ y, (u y).re) = 1 := (integral_re_zero u).trans hu0
  calc
    _ ≤ ∫ y, (u y).re * a := by
      apply integral_mono (hint 0) (hi.mul_const a)
      intro y
      change (u y).re * (f (0-y)).re ≤ (u y).re * a
      rcases le_or_gt t ‖y‖ with hy|hy
      · rw [Cutoff_outside hu hp y hy,Complex.zero_re,zero_mul,zero_mul]
      rw [zero_sub]
      exact mul_le_mul_of_nonneg_left (hnear y hy) (hp y)
    _ = _ := by rw [integral_mul_const, hm,one_mul]

#print axioms smoothed_bound

end Sharpness.Packing.Extension
