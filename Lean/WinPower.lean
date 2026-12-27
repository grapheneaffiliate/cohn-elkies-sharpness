import WinSquared
import WinAverage

/-! Finiteness and exact normalization for the squared Fourier monomials. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def power (f : Space d → ℂ) (y e : Space d) (n : ℕ) :=
  ∫ ξ, ‖mono e (V f y) n ξ‖^2

theorem sq_int (hf : Continuous f) (hi : Integrable f) (hj : Integrable (𝓕 f)) :
    Integrable (fun x => ‖f x‖^2) := by
  let C := ∫ ξ, ‖𝓕 f ξ‖
  have hc (x : Space d) : ‖f x‖ ≤ C := by
    rw [← hi.fourierInv_fourier_eq hj (hf.continuousAt (x:=x)),
      Real.fourierInv_eq_fourier_neg]
    exact Real.norm_fourier_le_integral_norm _ _
  have hq : Continuous (fun x => ‖f x‖^2) := hf.norm.pow 2
  refine (hi.norm.const_mul C).mono' hq.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

theorem mono_sq_int (h : Side f g) (h' : Side g f) (he : ‖e‖ ≤ 1) (hn : n ≤ 3) (y : Space d) :
    Integrable (fun ξ => ‖mono e (V f y) n ξ‖^2) :=
  sq_int (mono_cont (V_smooth h h' y).cont _ _) ((V_smooth h h' y).mono_int he hn)
    (jet_int h h' he hn y)

theorem power_zero (f : Space d → ℂ) (y e : Space d) :
    power f y e 0 = ∫ ξ, ‖V f y ξ‖^2 := by simp only [power,mono,pow_zero,one_mul]

theorem stripe_power (h : Side f g) (h' : Side g f) (he : ‖e‖ ≤ 1)
    (hn : n ≤ 3) (hL : 0 < L) (y : Space d) :
    Integrable (stripe e (D e (V f y) n) L) ∧
      (∫ x, stripe e (D e (V f y) n) L x) = 2*L * power f y e n := by
  have hu := stripe_average ((V_smooth h h' y).cD he hn) (D_sq_int h h' he hn y) hL e
  rw [D_square h h' he hn y] at hu
  exact hu


#print axioms sq_int
#print axioms mono_sq_int
#print axioms stripe_power
end Sharpness.Packing.Window
