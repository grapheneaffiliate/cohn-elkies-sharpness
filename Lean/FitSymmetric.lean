import FitPocket
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Dual form of local spanning, applied to the symmetric part of a general matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent
variable {Y : State d P} {i : Ix} {u v : Space d}

open ContinuousLinearMap

theorem probe (g : Good P s p R) {t : Space d} (ht : t ∈ ball p R)
    (M : Op d) (hB : 0 ≤ B)
    (hb : ∀ x ∈ window s t P.T, ∀ y ∈ s, dist x y = P.r →
      |⟪M (x-y),x-y⟫| ≤ B) (hv : ‖v‖ ≤ 1) :
    P.η * |⟪M v,v⟫| ≤ B := by
  let F : Op d := M + adjoint M
  have hs : F.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪F x,y⟫ = ⟪x,F y⟫
    change ⟪M x + adjoint M x,y⟫ = ⟪x,M y + adjoint M y⟫
    rw [inner_add_left,
      inner_add_right,adjoint_inner_right,adjoint_inner_left,add_comm]
  have he (x : Space d) : |⟪F x,x⟫| = 2 * |⟪M x,x⟫| := by
    change |⟪M x + adjoint M x,x⟫| = _
    rw [inner_add_left,adjoint_inner_left,real_inner_comm (M x),
      ← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : 2 * |⟪M v,v⟫| ≤ ‖F‖ := by
    rw [← he]
    exact (abs_real_inner_le_norm (F v) v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
        ((F.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)))
  suffices P.η * ‖F‖ ≤ 2*B by
    linarith only [this,mul_le_mul_of_nonneg_left h₁ P.hη.le]
  rcases (norm_nonneg F).eq_or_lt with h|h
  · rw [← h,mul_zero]
    linarith
  let S := ‖F‖⁻¹ • F
  have heS : S.toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.smul (c:=‖F‖⁻¹) (by simp) hs
  have hn : ‖S‖ = 1 := by
    rw [show S = ‖F‖⁻¹ • F by rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ h.ne']
  obtain ⟨x,hx,y,hy,hxy,hc⟩ := g.span t ht S heS hn
  change P.η < |⟪‖F‖⁻¹ • F (x-y), x-y⟫| at hc
  rw [real_inner_smul_left,abs_mul,abs_inv,abs_norm,he,
    inv_mul_eq_div,lt_div_iff₀ h] at hc
  linarith only [hc,hb x hx y (in_window.mp hy).1 hxy]

#print axioms probe
end Tangent
end Sharpness.Packing.Rigid
