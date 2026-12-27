import WinAxis
import Sharpness.Radial

/-! Gaussian majorants and absorption of polynomial weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def heat (a : ℝ) (x : Space d) := Real.exp (-a * ‖x‖^2)

theorem heat_pos (a : ℝ) (x : Space d) : 0 < heat a x := Real.exp_pos _

theorem heat_le (ha : 0 ≤ a) (x : Space d) : heat a x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))

theorem heat_add (a b : ℝ) (x : Space d) : heat (a+b) x = heat a x * heat b x := by
  rw [heat,heat,heat,neg_add,add_mul,Real.exp_add]

theorem heat_neg (a : ℝ) (x : Space d) : heat a (-x) = heat a x := by simp [heat]

theorem heat_cont (a : ℝ) : Continuous (heat a : Space d → ℝ) := by unfold heat;fun_prop

theorem heat_int (d : ℕ) (ha : 0 < a) : Integrable (heat a : Space d → ℝ) :=
  Sharpness.gaussian_integrable _ ha

theorem smaller_power (hx : 0 ≤ a) (hn : m ≤ n) : a^m ≤ 1+a^n := by
  rcases le_total a 1 with hl|hl
  · exact (pow_le_one₀ hx hl).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ hl hn).trans (le_add_of_nonneg_left zero_le_one)

theorem heat_absorb (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 ≤ r →
      r^n * Real.exp (-a*r^2) ≤ C * Real.exp (-(a/2)*r^2) := by
  obtain ⟨K,hK,h⟩ := exp_weight_bounded (by positivity : (0:ℝ) ≤ n) (half_pos ha)
  refine ⟨1+max 1 K,by positivity,fun r hr => ?_⟩
  have hl : (r^2)^n * Real.exp (-(a/2)*r^2) ≤ max 1 K := by
    rcases hr.eq_or_lt with h0|h0
    · subst r
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,Real.exp_zero,mul_one]
      exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (le_max_left _ _)
    simpa only [Real.rpow_natCast_mul,Real.rpow_natCast] using
      (h (r^2) (by positivity)).trans (le_max_right 1 K)
  have hi : r^n * Real.exp (-(a/2)*r^2) ≤ 1+max 1 K := by
    have he := Real.exp_le_one_iff.mpr
      (show -(a/2)*r^2 ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    have hm := smaller_power (n:=2*n) hr (show n ≤ 2*n by omega)
    rw [pow_mul] at hm
    linarith only [hl,he,mul_le_mul_of_nonneg_right hm (Real.exp_pos (-(a/2)*r^2)).le]
  rw [show -a*r^2 = -(a/2)*r^2 + -(a/2)*r^2 by ring,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

theorem heat_moment (d n : ℕ) (ha : 0 < a) :
    Integrable (fun x : Space d => ‖x‖^n * heat a x) := by
  obtain ⟨C,_,h⟩ := heat_absorb ha n
  apply ((heat_int d (half_pos ha)).const_mul C).mono' (by unfold heat;fun_prop)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (heat_pos a x).le)]
  exact h _ (norm_nonneg _)


#print axioms heat_int
#print axioms heat_absorb
#print axioms heat_moment
end Sharpness.Packing.Window
