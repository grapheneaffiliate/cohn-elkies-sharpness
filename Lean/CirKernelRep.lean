import CirKernel

/-! The universal kernel is the normalized Gaussian transform of squared length. -/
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

def weight (x : Space d) : ℂ := Real.exp (-‖x‖^2)

theorem weight_gauss (x : Space d) : weight x = gaussian (1:ℂ) x := by
  rw [weight,gaussian,Complex.ofReal_exp]
  push_cast
  congr 1
  ring

theorem weight_int (d : ℕ) : Integrable (weight : Space d → ℂ) := by
  rw [show (weight : Space d → ℂ) = gaussian (1:ℂ) from funext weight_gauss]
  exact gaussian_integrable _ _ (by simp)

theorem weight_cont (d : ℕ) : Continuous (weight : Space d → ℂ) := by
  unfold weight
  fun_prop

theorem arch_form (d : ℕ) (t : ℝ) :
    (∫ x : Space d, weight x * wave (t*‖x‖^2)) = (factor d 2 : ℂ) * kernel d t := by
  have hh := ft_param (q:=1) (by norm_num : 0 < (2:ℝ)) (by norm_num : 0 < (1:ℝ)) t
    (0:Space d)
  have he : 𝓕 (gaussian (param 2 1 t 1) : Space d → ℂ) 0 =
      (factor d 2 : ℂ) * kernel d t := by
    simpa [show ∀ b : ℂ, gaussian b (0 : Space d) = 1 by simp [gaussian]] using hh
  rw [Real.fourier_eq'] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← term_smul 2 1 t one_pos,one_smul]
  simp [term,Q,weight]

#print axioms weight_gauss
#print axioms arch_form
end Sharpness.Packing.Periodic.Circle
