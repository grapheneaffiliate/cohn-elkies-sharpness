import Sharpness.LargeInversion

/-!
# Holomorphy, boundedness and right boundary control for the rescaled Mellin transform
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Sharpness.Mellin
open MeasureTheory Set Complex.HadamardThreeLines
variable {k : ℕ} {f : ℝ → ℂ} {R N : ℝ}

private theorem twice_re (k : ℕ) (z : ℂ) :
    (2*(k:ℂ)*z).re = 2*(k:ℝ)*z.re := by simp [Complex.mul_re]

private theorem scaled_bound (hR : 0 < R) (hN : 0 < N)
    (hb : ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2*k → ‖mellin f s‖ ≤ C) :
    BddAbove ((norm ∘ scaledMellin k R N f) '' verticalClosedStrip 0 1) := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨(max R 1)^((2:ℝ)*k) * C / N,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  change ‖scaledMellin k R N f z‖ ≤ _
  rw [scaledMellin,norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hR,twice_re,
    Complex.sub_re,Complex.one_re,Complex.norm_of_nonneg hN.le]
  apply div_le_div_of_nonneg_right _ hN.le
  have hA : R^(2*(k:ℝ)*(1-z.re)) ≤ (max R 1)^((2:ℝ)*k) := by
    exact (Real.rpow_le_rpow hR.le (le_max_left R 1)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hz.2))).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_right _ _)
        (mul_le_of_le_one_right (by positivity) (sub_le_self _ hz.1)))
  have hB := hC (2*k*z) (by rw [twice_re]; exact mul_nonneg (by positivity) hz.1)
    (by rw [twice_re]; exact mul_le_of_le_one_right (by positivity) hz.2)
  exact mul_le_mul hA hB (norm_nonneg _) (by positivity)

private theorem scaled_diff (hR : 0 < R)
    (hd : ∀ s : ℂ, 0 ≤ s.re → DifferentiableAt ℂ (mellin f) s) :
    DifferentiableOn ℂ (scaledMellin k R N f) (verticalClosedStrip 0 1) := by
  intro z hz
  have h0 : 0 ≤ z.re := hz.1
  have hA : DifferentiableAt ℂ (fun w : ℂ => (R:ℂ)^(2*(k:ℂ)*(1-w))) z := by
    apply DifferentiableAt.const_cpow _ (Or.inl (Complex.ofReal_ne_zero.mpr hR.ne'))
    fun_prop
  have hB : DifferentiableAt ℂ (fun w : ℂ => mellin f (2*k*w)) z :=
    (hd (2*k*z) (by rw [twice_re]; positivity)).comp z
      (show DifferentiableAt ℂ (fun w : ℂ => 2*k*w) z by fun_prop)
  exact ((hA.mul hB).div_const (N:ℂ)).differentiableWithinAt

theorem scaled_upper (hk : 0 < k) (hR : 0 < R)
    (_hc : ∀ s : ℂ, 0 ≤ s.re → MellinConvergent f s)
    (hd : ∀ s : ℂ, 0 ≤ s.re → DifferentiableAt ℂ (mellin f) s)
    (hb : ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2*k → ‖mellin f s‖ ≤ C)
    (hN : 0 < ∫ r in Ioi (0:ℝ), r^(2*k-1:ℕ)*‖f r‖) :
    let N := ∫ r in Ioi (0:ℝ), r^(2*k-1:ℕ)*‖f r‖
    DifferentiableOn ℂ (scaledMellin k R N f) (verticalClosedStrip 0 1) ∧
    BddAbove ((norm ∘ scaledMellin k R N f) '' verticalClosedStrip 0 1) ∧
    (∀ z : ℂ, z.re = 1 → ‖scaledMellin k R N f z‖ ≤ 1) := by
  intro N
  refine ⟨scaled_diff hR hd,scaled_bound hR hN hb,?_⟩
  intro z hz
  have h0 : (2*(k:ℂ)*(1-z)).re = 0 := by rw [twice_re,Complex.sub_re,Complex.one_re,hz];ring
  have hr : (2*(k:ℂ)*z).re = 2*(k:ℝ) := by rw [twice_re,hz,mul_one]
  rw [scaledMellin,norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hR,h0,
    Real.rpow_zero,one_mul,Complex.norm_of_nonneg hN.le,div_le_one hN]
  refine (norm_integral_le_integral_norm (fun r : ℝ => (r:ℂ)^(2*k*z-1) • f r)
    (μ := volume.restrict (Ioi 0))).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hpos
  change 0 < r at hpos
  have he : (2*(k:ℝ)-1) = ((2*k-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k)]
    push_cast
    rfl
  dsimp only
  rw [norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos hpos,Complex.sub_re,Complex.one_re,
    hr,he,Real.rpow_natCast]

#print axioms scaled_upper
end Sharpness.Mellin
