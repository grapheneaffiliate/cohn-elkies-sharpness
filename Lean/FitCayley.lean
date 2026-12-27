import FitCommon
import Mathlib.Tactic.Module

/-! Exact orthogonal correction of a skew map, with a quadratic remainder. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace RigidPair
open Tangent
variable {Y : State d P} {v u : Space d} {a b t ε : ℝ}

abbrev Orth (d : ℕ) := Space d ≃ₗᵢ[ℝ] Space d
variable {K : Op d}

theorem skew_norm (hK : Skew K) (t : ℝ) (x : Space d) :
    ‖perturb K t x‖^2 = ‖x‖^2 + t^2*‖K x‖^2 := by
  change ‖x+t • K x‖^2 = _
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm (K x),hK,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem skew_bij (hK : Skew K) (t : ℝ) : Function.Bijective (perturb K t) := by
  have hi : Function.Injective (perturb K t) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    have h := skew_norm hK t z
    rw [hz,norm_zero] at h
    exact norm_le_zero_iff.mp (by
      nlinarith only [h,norm_nonneg z, mul_nonneg (sq_nonneg t) (sq_nonneg ‖K z‖)])
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem cayley (hk : Skew K) (t : ℝ) :
    ∃ O : Orth d, ∀ v, ‖v+(2*t) • K v - O v‖ ≤ 2*t^2 * ‖K‖^2 * ‖v‖ := by
  let A := LinearEquiv.ofBijective (perturb K (-t)) (skew_bij hk _)
  let B := LinearEquiv.ofBijective (perturb K t) (skew_bij hk _)
  let O := A.symm.trans B
  have e (x : Space d) : O (A x) = B x := by
    rw [show O = A.symm.trans B by rfl,LinearEquiv.trans_apply,A.symm_apply_apply]
  have hn (v : Space d) : ‖O v‖ = ‖v‖ := by
    obtain ⟨x,rfl⟩ := A.surjective v
    rw [e]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖perturb K t x‖^2 = ‖perturb K (-t) x‖^2
    rw [skew_norm hk,skew_norm hk,neg_sq]
  refine ⟨⟨O,hn⟩,fun v => ?_⟩
  obtain ⟨x,rfl⟩ := A.surjective v
  have hx : ‖x‖ ≤ ‖A x‖ :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg (-t))
      (sq_nonneg ‖K x‖))).trans_eq (skew_norm hk (-t) x).symm) (norm_nonneg _)
  change ‖A x + (2*t) • K (A x) - O (A x)‖ ≤ _
  have h₁ : A x + (2*t) • K (A x) - O (A x) = (-(2*t^2)) • K (K x) := by
    rw [e]
    change x + (-t) • K x + (2*t) • K (x + (-t) • K x) - (x + t • K x) = _
    rw [map_add,map_smul]
    module
  rw [h₁,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 2*t^2)]
  have h₂ : ‖K (K x)‖ ≤ ‖K‖ * (‖K‖*‖A x‖) := by
    exact (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((K.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*t^2)).trans_eq (by ring)

#print axioms cayley
end RigidPair
end Sharpness.Packing.Rigid
