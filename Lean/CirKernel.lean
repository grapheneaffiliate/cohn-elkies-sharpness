import CirCover

/-! Integrability of the universal kernel and suppression outside the central arc. -/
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

theorem kernel_majorant (hd : 5 ≤ d) (u : ℝ) :
    ‖kernel d u‖ ≤ 2 * (1+u^2)⁻¹ := by
  have hz := Z_lower u
  have hp : 0 < ‖Z u‖ := norm_pos_iff.mpr (Z_ne u)
  have h1 : 1+u^2 ≤ 2 * ‖Z u‖^2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (Z_linear u) 2
    rw [sq_abs] at ht
    nlinarith
  have h2 : ‖Z u‖^2 ≤ ‖Z u‖^nu d := by
    simpa using Real.rpow_le_rpow_of_exponent_le hz (nu_gt hd).le
  rw [kernel_norm,Real.rpow_neg hp.le,← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (by positivity),
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem kernel_int (hd : 5 ≤ d) : Integrable (kernel d) := by
  apply (integrable_inv_one_add_sq.const_mul 2).mono' (kernel_cont d).aestronglyMeasurable
  exact Filter.Eventually.of_forall (kernel_majorant hd)

theorem kernel_outer (hd : 5 ≤ d) (hR : 0 < R) (ht : 1/R ≤ |t|) :
    R^d * ‖kernel d (R^2*t)‖ ≤ R^nu d := by
  have hZ : R ≤ ‖Z (R^2*t)‖ := by
    apply le_trans _ (Z_linear _)
    rw [abs_mul,abs_of_pos (by positivity : 0 < R^2)]
    have hv := (div_le_iff₀ hR).mp ht
    nlinarith [mul_le_mul_of_nonneg_left hv hR.le]
  rw [kernel_norm]
  have hh : 0 ≤ nu d := (nu_pos (by omega : 0 < d)).le
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hR hZ (neg_nonpos.mpr hh)) (by positivity : 0 ≤ R^d)) ?_
  rw [Real.rpow_neg hR.le,← rpow_twice d hR.le]
  apply le_of_eq
  field_simp

theorem kernel_factor_outer (hd : 5 ≤ d) (ha : 0 < a) (hR : 0 < R) (ht : 1/R ≤ |t|) :
    ‖(↑(factor d a * R^d) : ℂ) * kernel d (R^2*t)‖ ≤ factor d a * R^nu d := by
  have hp := factor_pos d ha
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity :
    0 < factor d a * R^d),mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_outer hd hR ht) hp.le

#print axioms kernel_int
#print axioms kernel_outer
#print axioms kernel_factor_outer
end Sharpness.Packing.Periodic.Circle
