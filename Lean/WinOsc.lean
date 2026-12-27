import WinHeat

/-! Fourier normalization, reflection and the pairing formula on integrable functions. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def osc (x y : Space d) := wave (-⟪x,y⟫)

theorem osc_eq (x y : Space d) : osc x y = Complex.exp (Sharpness.phase y x) := by
  unfold osc wave Sharpness.phase
  push_cast
  congr 1
  ring

theorem osc_norm (x y : Space d) : ‖osc x y‖ = 1 := wave_norm _

theorem osc_comm (x y : Space d) : osc x y = osc y x := by rw [osc,osc,real_inner_comm]

theorem osc_add (x y z : Space d) : osc (x+y) z = osc x z * osc y z := by
  simp only [osc,inner_add_left,neg_add,wave_add]

theorem osc_sum (x y z : Space d) : osc x (y+z) = osc x y * osc x z := by
  simp only [osc,inner_add_right,neg_add,wave_add]

theorem osc_neg (x y : Space d) : osc x (-y) = conj (osc x y) := by
  simp only [osc,wave,inner_neg_right,neg_neg,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,map_neg,map_ofNat,Complex.ofReal_neg]
  congr 1
  ring

theorem ft (f : Space d → ℂ) (y : Space d) : 𝓕 f y = ∫ x, osc x y * f x := by
  rw [Real.fourier_eq']
  simp only [osc_eq,Sharpness.phase,smul_eq_mul]

theorem ft_conj (f : Space d → ℂ) (y : Space d) :
    𝓕 (fun x => conj (f x)) y = conj (𝓕⁻ f y) := by
  rw [Real.fourierInv_eq_fourier_neg,ft,ft,← integral_conj]
  simp only [osc_neg,map_mul,starRingEnd_self_apply]

theorem pair_flip (hf : Integrable f) (hg : Integrable g) (hc : Continuous f) (hd : Continuous g) :
    (∫ x, 𝓕 f x * g x) = ∫ x, f x * 𝓕 g x := by
  have hi : Integrable (Function.uncurry (fun x y => osc x y * f x * g y))
      (volume.prod volume) := by
    refine (hf.norm.mul_prod hg.norm).mono' (by unfold Function.uncurry osc wave;fun_prop) ?_
    refine Eventually.of_forall fun z => ?_
    simp only [Function.uncurry,norm_mul,osc_norm,one_mul,le_refl]
  rw [← show (∫ y, ∫ x, osc x y * f x * g y) = ∫ y, 𝓕 f y * g y by
    simp only [ft,integral_mul_const],← integral_integral_swap hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [ft,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [osc_comm x y]
  ring


#print axioms osc_neg
#print axioms ft
#print axioms ft_conj
#print axioms pair_flip
end Sharpness.Packing.Window
