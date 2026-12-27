import WinSquare

/-! Moment three controls all directional derivatives up to order three. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def mono (e : Space d) (φ : Space d → ℂ) (n : ℕ) (ξ : Space d) :=
  Sharpness.phase e ξ ^ n * φ ξ

def jetVal (e : Space d) (φ : Space d → ℂ) (n : ℕ) := 𝓕 (mono e φ n)

structure Smooth (φ : Space d → ℂ) : Prop where
  cont : Continuous φ
  int : Integrable φ
  third : Integrable (fun ξ => ‖ξ‖^3 * ‖φ ξ‖)

theorem mono_cont (h : Continuous φ) (e : Space d) (n : ℕ) :
    Continuous (mono e φ n) := by unfold mono Sharpness.phase;fun_prop

theorem mono_norm (e ξ : Space d) (φ : Space d → ℂ) (n : ℕ) :
    ‖mono e φ n ξ‖ = (2*π*|⟪ξ,e⟫|)^n * ‖φ ξ‖ := by
  have hp : ‖Sharpness.phase e ξ‖ = 2*π*|⟪ξ,e⟫| := by
    rw [Sharpness.phase,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_mul,abs_neg,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [mono,norm_mul,norm_pow,hp]

theorem mono_bound (he : ‖e‖ ≤ 1) (φ : Space d → ℂ) (n : ℕ) (ξ : Space d) :
    ‖mono e φ n ξ‖ ≤ (2*π)^n * (‖ξ‖^n * ‖φ ξ‖) := by
  have ho := (abs_real_inner_le_norm ξ e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  rw [mono_norm,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ho (by positivity)) _) (norm_nonneg _)

theorem Smooth.pow (h : Smooth φ) (hn : n ≤ 3) :
    Integrable (fun ξ => ‖ξ‖^n * ‖φ ξ‖) := by
  refine (h.int.norm.add h.third).mono' ((continuous_norm.pow n).mul h.cont.norm).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [add_mul,one_mul,Pi.add_apply] using mul_le_mul_of_nonneg_right
    (smaller_power (norm_nonneg ξ) hn) (norm_nonneg (φ ξ))

theorem Smooth.mono_int (h : Smooth φ) (he : ‖e‖ ≤ 1) (hn : n ≤ 3) :
    Integrable (mono e φ n) :=
  ((h.pow hn).const_mul ((2*π)^n)).mono' (mono_cont h.cont _ _).aestronglyMeasurable
    (Eventually.of_forall (mono_bound he φ n))

theorem Smooth.continuous (h : Smooth φ) (he : ‖e‖ ≤ 1) (hn : n ≤ 3) :
    Continuous (jetVal e φ n) := Sharpness.continuous_fourier (h.mono_int he hn)

theorem jetVal_zero (e : Space d) (φ : Space d → ℂ) : jetVal e φ 0 = 𝓕 φ := by
  have he : mono e φ 0 = φ := by ext; simp [mono]
  rw [jetVal,he]


#print axioms mono_bound
#print axioms Smooth.mono_int
#print axioms Smooth.continuous
#print axioms jetVal_zero
end Sharpness.Packing.Window
