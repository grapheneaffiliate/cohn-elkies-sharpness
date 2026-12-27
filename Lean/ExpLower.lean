import ExpTransfer
import ExpBall

/-! A cutoff chosen at the test point supplies a lower bound throughout its amplitude ball. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {α β p q : ℝ}
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem ball_cap (hα : 0 < α) (x : Space d) :
    ∃ n, ∀ z ∈ ball x 1,
      Real.exp (α/2 * U x) / Real.exp α ≤ cap α n z := by
  obtain ⟨n,hn⟩ := exists_nat_ge (Real.exp (α/2 * U x))
  have he : cap (α/2) n x = Real.exp (α/2*U x) :=
    min_eq_left (hn.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨n,fun z hz => ?_⟩
  have hu : U (x-z) ≤ 1 := by
    rw [mem_ball,dist_eq_norm,norm_sub_rev] at hz
    exact pow_le_one₀ (norm_nonneg _) hz.le
  rw [div_le_iff₀ (Real.exp_pos _),← he]
  exact (cap_shift hα n x z).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hα.le hu)) (cap_pos _ _ _).le)

theorem ball_lower (h : Side f g) (h' : Side g f) (hα : 0 < α)
    (hB : ∀ n, (∫ z, cap α n z * density2 f z) ≤ B)
    (hr : 0 < r) (hr' : r ≤ 1) (hm : ∀ z ∈ ball x r, ‖f x‖/2 ≤ ‖f z‖) :
    r^d * vol d 1 * (Real.exp (α/2*U x) / Real.exp α * (‖f x‖/2)^2) ≤ B := by
  obtain ⟨n,hn⟩ := ball_cap hα x
  let v := Real.exp (α/2*U x) / Real.exp α * (‖f x‖/2)^2
  have hi := cap_int (density2_int h h') α n
  have hc : IntegrableOn (fun _ => v) (ball x r) :=
    integrableOn_const measure_ball_lt_top.ne
  have ht : (∫ z in ball x r, v) ≤ ∫ z in ball x r, cap α n z * density2 f z := by
    apply setIntegral_mono_on hc hi.integrableOn measurableSet_ball
    intro z hz
    exact mul_le_mul (hn z (ball_subset_ball hr' hz))
      (pow_le_pow_left₀ (by positivity) (hm _ hz) 2) (sq_nonneg _) (cap_pos _ _ _).le
  rw [setIntegral_const,smul_eq_mul,Rigid.ball_vol x hr] at ht
  have hv := setIntegral_le_integral (s:=ball x r) hi (Eventually.of_forall fun z =>
    mul_nonneg (cap_pos _ _ _).le (sq_nonneg ‖f z‖))
  exact ht.trans (hv.trans (hB n))


#print axioms ball_cap
#print axioms ball_lower
end Sharpness.Packing.Window
