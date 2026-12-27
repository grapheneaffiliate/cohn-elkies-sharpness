import FitSymmetric

/-! Preservation of one contact length controls its longitudinal linear strain. -/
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

def Long (Y : State d P) :=
  ∀ x ∈ Y.s, ∀ y ∈ Y.s, dist x y = P.r →
    |⟪Y.w x-Y.w y,x-y⟫| ≤ ‖Y.w x-Y.w y‖^2

theorem young {ε b a : ℝ} (he : 0 < ε) (ha : a^2 ≤ b) : a ≤ ε + ε⁻¹ * b := by
  apply le_of_mul_le_mul_left _ he
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ he.ne',one_mul]
  nlinarith only [ha,sq_nonneg (a-ε/2),sq_nonneg ε]

theorem edge_norm {D C : ℝ} {M : Op d} (hR : 1 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : ‖M‖^2 ≤ R*D) (hw : |⟪u,v⟫| ≤ ‖u‖^2)
    (hc : ‖R • u - M v‖^2 ≤ C*D) :
    |⟪R • u,v⟫| ≤ (2*C+2*‖v‖^2)*D := by
  have hp : 0 < R := by linarith
  have hm : ‖M v‖^2 ≤ R*D*‖v‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (M.le_opNorm v) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hM (sq_nonneg _)
  have h := square_sub (R • u) 0 (M v)
  rw [sub_zero,sub_zero,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos hp] at h
  rw [real_inner_smul_left,abs_mul,abs_of_pos hp]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h,hm,hc,mul_le_mul_of_nonneg_left hw (sq_nonneg R),
    le_mul_of_one_le_left (mul_nonneg hC hD) hR]

theorem edge_strain {D C ε : ℝ} {M : Op d} (hR : 1 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : ‖M‖^2 ≤ R*D) (hw : |⟪u,v⟫| ≤ ‖u‖^2)
    (hc : ‖R • u - M v‖^2 ≤ C*D) (he : 0 < ε) :
    |⟪M v,v⟫| ≤ ‖v‖*ε + (2*C+2*‖v‖^2+‖v‖*ε⁻¹*C)*D := by
  have h₁ := edge_norm hR hC hD hM hw hc
  have h₂ := abs_real_inner_le_norm (R • u - M v) v
  rw [inner_sub_left] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (young he hc) (norm_nonneg v)
  have h₄ := abs_sub_le ⟪M v,v⟫ ⟪R • u,v⟫ 0
  rw [sub_zero,abs_sub_comm,sub_zero] at h₄
  linarith only [h₁,h₂,h₃,h₄]

theorem norm_cost (hh : h i ≤ 1/2) (z : Space d) :
    ‖A Y i z‖^2 ≤ Y.R * bill Y i z := by
  have hA := A2_nn Y i z
  have hR := Y.pos
  have hl : length Y i ≤ Y.R := mul_le_of_le_one_right hR.le (by linarith)
  have h := mul_le_mul_of_nonneg_right hl
    (mul_nonneg (inv_nonneg.mpr (length_pos Y i).le) hA)
  rw [← mul_assoc,mul_inv_cancel₀ (length_pos Y i).ne',one_mul] at h
  unfold bill
  linarith only [A2_le Y i z,h,mul_nonneg hR.le (J_nn Y i z)]

#print axioms edge_strain
#print axioms norm_cost
end Tangent
end Sharpness.Packing.Rigid
