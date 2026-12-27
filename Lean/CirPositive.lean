import CirFubini

/-! Detecting a strictly positive Fourier coefficient at a strictly positive real scale. -/
set_option autoImplicit false
set_option maxHeartbeats 145000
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

theorem pairing_pos (hd : 5 ≤ d) {φ : 𝓢(ℝ,ℂ)} (hp : ∀ x, 0 ≤ (φ x).re) (h1 : φ 1 = 1) :
    0 < (pairing d φ).re := by
  obtain ⟨hi,he⟩ := swap_gauss φ d
  have hcont : Continuous fun x : Space d => (weight x * φ (‖x‖^2)).re :=
    Complex.continuous_re.comp ((weight_cont d).mul (φ.continuous.comp (continuous_norm.pow 2)))
  let x : Space d := EuclideanSpace.single (⟨0,by omega⟩ : Fin d) (1:ℝ)
  have hx : ‖x‖ = 1 := by simp [x]
  have hnn : ∀ x : Space d, 0 ≤ (weight x * φ (‖x‖^2)).re := by
    intro y
    rw [weight,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (Real.exp_pos (-‖y‖^2)).le (hp (‖y‖^2))
  have hn : (weight x * φ (‖x‖^2)).re ≠ 0 := by
    simp only [hx,one_pow,h1,mul_one,weight,Complex.ofReal_re]
    exact (Real.exp_pos _).ne'
  have hr : (∫ x : Space d, (weight x * φ (‖x‖^2)).re) =
      (∫ x : Space d, weight x * φ (‖x‖^2)).re := integral_re hi
  have hj := integral_pos_of_integrable_nonneg_ne_zero
    (f:=fun y : Space d => (weight y * φ (‖y‖^2)).re) (x:=x) hcont hi.re hnn hn
  rw [hr,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hj
  exact pos_of_mul_pos_right hj (factor_pos _ (by norm_num)).le

theorem arch_positive (hd : 5 ≤ d) :
    ∃ x : ℝ, 0 < x ∧ 0 < (projected d x).re := by
  obtain ⟨φ,hr,hp,h1,hz⟩ := bump_pos
  obtain ⟨hi,he⟩ := swap_kernel hd φ
  by_contra! h
  have hu : (∫ x, (φ x * projected d x).re) =
      (∫ x, φ x * projected d x).re := integral_re hi
  have ht := pairing_pos hd hp h1
  rw [← he,← hu] at ht
  refine ht.not_ge (integral_nonpos_of_ae (Eventually.of_forall fun y => ?_))
  change (φ y * projected d y).re ≤ 0
  rcases le_or_gt y 0 with hy|hy
  · simp [hz y hy]
  rw [Complex.mul_re,hr,zero_mul,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (hp y) (h y hy)

#print axioms pairing_pos
#print axioms arch_positive
end Sharpness.Packing.Periodic.Circle
