import DilStream

/-! One represented shell controls every radius up to the next shell. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Dilation
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}


open Rigid HalfMass
open _root_.Sharpness.Packing.Periodic.Circle
variable {P : Params} {n m q N : ℕ}
variable {u v H M D C₀ : ℝ} {S K : Finset (Space d)}
variable {φ ψ : 𝓢(Space d,ℂ)}
variable {ρ : ℕ → ℝ} {A c : ℝ} {F : ℝ → ℝ}

variable {i : ℕ}

theorem Spacing.ratio (h : Spacing ρ A) (hv : ρ i ≤ r) (hw : r ≤ ρ (i+1)) :
    1 ≤ r/ρ i ∧ r/ρ i ≤ 5/4 ∧ (r/ρ i-1)*(ρ i)^2 ≤ A := by
  have hp := h.positive i
  have he : (r/ρ i-1)*(ρ i)^2 = (r-ρ i)*ρ i := by field_simp
  have hh : (r/ρ i-1)*(ρ i)^2 ≤ A := by
    rw [he]
    nlinarith [h.next i,mul_nonneg (sub_nonneg.mpr hv) (hp.trans_le hv).le,
      pow_le_pow_left₀ (hp.trans_le hv).le hw 2]
  refine ⟨(one_le_div hp).mpr hv,?_,hh⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith [h.wide i]

theorem Spacing.bracket (h : Spacing ρ A) (hr : ρ 0 ≤ r) :
    ∃ i, ρ i ≤ r ∧ r ≤ ρ (i+1) := by
  have hs : ∃ i, r < ρ i := (h.grows.eventually (eventually_gt_atTop r)).exists
  have hm := Nat.find_spec hs
  cases he : Nat.find hs with
  | zero => rw [he] at hm;exact (hr.not_gt hm).elim
  | succ i =>
    rw [he] at hm
    exact ⟨i,le_of_not_gt (Nat.find_min hs (show i < Nat.find hs by omega)),hm.le⟩

theorem Stream.point (h : Stream d ρ F A c) (hd : 2 ≤ d) (hr : ρ 0 ≤ r) :
    r^(d+2) * F r ≤ 2^(d+2) * (c*A^2) := by
  obtain ⟨i,hi,hj⟩ := h.bracket hr
  have hp := h.positive i
  have hl := h.nn r
  obtain ⟨hu,hu',hA⟩ := h.ratio hi hj
  have hs := h.bound _ hu (by linarith) {i}
  rw [sum_singleton,div_mul_cancel₀ _ hp.ne'] at hs
  have hc := h.hc
  calc
    _ ≤ (2*ρ i)^(d+2) * F r := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp.trans_le hi).le
        (hj.trans (h.le_two i)) _) hl
    _ = 2^(d+2) * (ρ i ^ 4 * (ρ i ^ (d-2) * F r)) := by
      rw [mul_pow,← mul_assoc (ρ i ^ 4),← pow_add,show 4+(d-2) = d+2 by omega,mul_assoc]
    _ ≤ 2^(d+2) * (ρ i ^ 4 * (c*(r/ρ i-1)^2)) := by gcongr
    _ = 2^(d+2) * (c*((r/ρ i-1)*(ρ i)^2)^2) := by ring
    _ ≤ _ := by
      have hr' := sub_nonneg.mpr hu
      gcongr

#print axioms Spacing.ratio
#print axioms Spacing.bracket
#print axioms Stream.point
end Sharpness.Packing.Periodic.Dilation
