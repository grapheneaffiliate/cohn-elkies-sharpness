import WinEnvelope

/-! Uniform Gaussian bounds on the directional factors, including the third derivative. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem vel_bound (he : ‖e‖ ≤ 1) (x : Space d) : |velocity e x| ≤ 2*π*‖x‖ := by
  rw [velocity,abs_mul,abs_mul,abs_neg,abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm x e).trans (mul_le_of_le_one_right (norm_nonneg _) he)) (by positivity)

theorem accel_bound (he : ‖e‖ ≤ 1) : |accel e| ≤ 2*π := by
  rw [accel,abs_mul,abs_mul,abs_neg,abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) he)

theorem heat_bounds (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : Space d, ‖e‖ ≤ 1 → ∀ x : Space d,
      |heat π x| ≤ C * heat (π/2) x ∧ |H₁ e x| ≤ C * heat (π/2) x ∧
      |H₂ e x| ≤ C * heat (π/2) x ∧ |H₃ e x| ≤ C * heat (π/2) x := by
  obtain ⟨M,hM,hm⟩ := heat_envelope d
  let c := 2*π
  have hc : 0 < c := by unfold c;positivity
  refine ⟨(1 + c + (c^2+c) + (c^3+3*c*c))*M,by positivity,fun e he x => ?_⟩
  have hp := (heat_pos π x).le
  have hq := (heat_pos (π/2) x).le
  have ht (n : ℕ) (hn : n ≤ 3) :
      |velocity e x|^n * heat π x ≤ c^n * (M * heat (π/2) x) := by
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (vel_bound he x) n) hp).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm _ hn x) (by positivity)
  have h₀ : heat π x ≤ M * heat (π/2) x := by simpa using hm 0 (by decide) x
  have h₁ := ht 1 (by decide)
  rw [pow_one,pow_one] at h₁
  have h₂ := mul_le_mul (show |accel e| ≤ c from accel_bound he) h₀ hp hc.le
  have h₃ := mul_le_mul (show |accel e| ≤ c from accel_bound he) h₁
    (mul_nonneg (abs_nonneg _) hp) hc.le
  have ha := mul_nonneg hM.le hq
  have hb := mul_nonneg hc.le ha
  have hd := mul_nonneg (sq_nonneg c) ha
  have hj := mul_nonneg (pow_nonneg hc.le 3) ha
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_of_nonneg hp]
    linarith only [h₀,hb,hd,hj]
  · rw [H₁,abs_mul,abs_of_nonneg hp]
    linarith only [h₁,ha,hb,hd,hj]
  · rw [H₂,abs_mul,abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hp).trans ?_
    rw [abs_pow]
    linarith only [ht 2 (by decide),h₂,ha,hb,hd,hj]
  rw [H₃,abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hp).trans ?_
  rw [abs_pow,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith only [ht 3 (by decide),h₃,ha,hb,hd]


#print axioms heat_bounds
end Sharpness.Packing.Window
