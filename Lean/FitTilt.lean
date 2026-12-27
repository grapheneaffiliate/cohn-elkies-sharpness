import FitData

/-! Slopes of paraboloids supporting a scalar function on a finite patch. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Support
variable {u : Space d → ℝ} {a M A : ℝ} {v w : Space d}

def score (p : Space d) (R A : ℝ) (u : Space d → ℝ) (v x : Space d) :=
  R^2 * u x - A * ‖x-p‖^2 + ⟪v,x-p⟫

def Supports (s : Finset (Space d)) (p : Space d) (R A : ℝ)
    (u : Space d → ℝ) (x v : Space d) :=
  ∀ y ∈ window s p R, score p R A u v y ≤ score p R A u v x

theorem peak (hp : p ∈ s) (hR : 0 < R) (ha : 0 < a) (hm : a ≤ u p)
    (hu : ∀ x ∈ window s p R, u x ≤ M) (hv : ‖v‖ < a/2*R) :
    ∃ x ∈ window s p (R/2), a/2 ≤ u x ∧ Supports s p R (8*M) u x v := by
  have h0 := in_window.mpr ⟨hp,show dist p p < R by simpa using hR⟩
  have hM : 0 < M := ha.trans_le (hm.trans (hu _ h0))
  obtain ⟨x,hx,h⟩ := (window s p R).exists_max_image (score p R (8*M) u v) ⟨p,h0⟩
  have hb := h p h0
  simp only [score,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,sub_zero,inner_zero_right,add_zero] at hb
  have hxR := (in_window.mp hx).2
  rw [dist_eq_norm] at hxR
  have ht : ⟪v,x-p⟫ ≤ a/2 * R^2 := by
    calc
      _ ≤ ‖v‖ * ‖x-p‖ := (abs_le.mp (abs_real_inner_le_norm _ _)).2
      _ ≤ (a/2*R)*R := mul_le_mul hv.le hxR.le (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h₁ : R^2*(a/2)+8*M*‖x-p‖^2 ≤ R^2*u x := by
    linarith only [ht,hb,mul_le_mul_of_nonneg_left hm (sq_nonneg R)]
  refine ⟨x,in_window.mpr ⟨(in_window.mp hx).1,?_⟩,?_,h⟩
  · rw [dist_eq_norm]
    by_contra! h'
    have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hR).le h' 2) hM.le
    linarith only [hl,h₁,mul_le_mul_of_nonneg_left (hu _ hx) (sq_nonneg R),
      mul_pos (sq_pos_of_pos hR) ha,mul_pos (sq_pos_of_pos hR) hM]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
    linarith only [h₁,mul_nonneg hM.le (sq_nonneg ‖x-p‖)]

#print axioms peak
end Support
end Sharpness.Packing.Rigid
