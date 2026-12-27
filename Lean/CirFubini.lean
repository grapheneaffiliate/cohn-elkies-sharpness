import CirArchTest
import CirKernelRep

/-! Two absolutely integrable descriptions of the test against the kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

theorem swap_wave {V : Type*} [TopologicalSpace V] [MeasureSpace V]
    [BorelSpace V] [SecondCountableTopology V] [SFinite (volume : Measure V)]
    {F : V → ℂ} {z : V → ℝ} {g : ℝ → ℂ}
    (hf : Integrable F) (hc : Continuous F) (hz : Continuous z)
    (hg : Integrable g) (hd : Continuous g) :
    Integrable (fun x => F x * (∫ t, wave (t*z x) * g t)) ∧
    (∫ x, F x * (∫ t, wave (t*z x) * g t)) =
      ∫ t, (∫ x, F x * wave (t*z x)) * g t := by
  have hp := product_int hf hc hz hg hd
  refine ⟨?_,?_⟩
  · simpa only [Function.uncurry,mul_assoc,integral_const_mul] using hp.integral_prod_left
  rw [← show (∫ t, ∫ x, F x * wave (t*z x) * g t) = (∫ t, (∫ x, F x * wave (t*z x)) * g t) by simp only [integral_mul_const]]
  simpa only [mul_assoc,integral_const_mul] using integral_integral_swap hp

theorem forward_bump (φ : 𝓢(ℝ,ℂ)) (t : ℝ) :
    (∫ x : ℝ, φ x * wave (t * -x)) = (𝓕 φ) t := by
  rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [wave,Real.inner_apply,smul_eq_mul,mul_comm (φ x)]
  push_cast
  congr 2
  ring

def pairing (d : ℕ) (φ : 𝓢(ℝ,ℂ)) := ∫ t, (𝓕 φ) t * kernel d t

theorem swap_gauss (φ : 𝓢(ℝ,ℂ)) (d : ℕ) :
    Integrable (fun x : Space d => weight x * φ (‖x‖^2)) ∧
    (∫ x : Space d, weight x * φ (‖x‖^2)) = (factor d 2 : ℂ) * pairing d φ := by
  have hx := swap_wave (weight_int d) (weight_cont d)
    (show Continuous (fun x : Space d => ‖x‖^2) from continuous_norm.pow 2)
    (𝓕 φ).integrable (𝓕 φ).continuous
  simp only [inv_bump, arch_form] at hx
  refine ⟨hx.1,hx.2.trans ?_⟩
  rw [pairing,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  ring

def projected (d : ℕ) (x : ℝ) := ∫ t, wave (t * -x) * kernel d t

theorem swap_kernel (hd : 5 ≤ d) (φ : 𝓢(ℝ,ℂ)) :
    Integrable (fun x => φ x * projected d x) ∧
    (∫ x, φ x * projected d x) = pairing d φ := by
  simpa only [projected,pairing,forward_bump] using swap_wave φ.integrable φ.continuous
    (show Continuous (fun x : ℝ => -x) from continuous_neg) (kernel_int hd) (kernel_cont d)

#print axioms swap_wave
#print axioms forward_bump
#print axioms swap_gauss
#print axioms swap_kernel
end Sharpness.Packing.Periodic.Circle
