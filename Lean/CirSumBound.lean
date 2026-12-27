import CirCorr

/-! From translation support to the precise square-root estimate. -/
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

variable [NeZero q]

theorem sum_bound {F : Residues d q → ℂ} (hf : ∀ v, ‖F v‖ = 1) (hK : 0 < K)
    (h : ∀ u, corr F u ≠ 0 → K • u = 0) :
    ‖∑ u, F u‖^2 ≤ ((K:ℝ)^d) * (q:ℝ)^d := by
  classical
  let W := {u : Residues d q // K • u = 0}
  have he : ∑ u, corr F u = ∑ u : W, corr F u := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun u : Residues d q => K • u = 0) (corr F)]
    suffices hh : ∑ u : {u : Residues d q // ¬ K • u = 0}, corr F u = 0 by rw [hh,add_zero]
    exact sum_eq_zero fun u _ => Classical.byContradiction fun hu => u.property (h _ hu)
  calc
    _ = ‖∑ u, corr F u‖ := by rw [corr_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sq_nonneg _)]
    _ = ‖∑ u : W, corr F u‖ := by rw [he]
    _ ≤ ∑ u : W, ‖corr F u‖ := norm_sum_le _ _
    _ ≤ ∑ _u : W, (q:ℝ)^d := Finset.sum_le_sum fun u _ => by
      simpa only [card_res,Nat.cast_pow] using corr_bound hf u.val
    _ = (Fintype.card W : ℝ) * (q:ℝ)^d := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_torsion d q K hK)
      (by positivity)

#print axioms sum_bound
end Sharpness.Packing.Periodic.Circle
