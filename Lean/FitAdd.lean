import FitLimit

/-! Rigidity of equal-length steps in Hilbert space, with no differentiability premise. -/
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
variable (X : ℕ → State d P)

theorem parallelogram (i : Ix) (x y : Space d) :
    ‖D X i (x+y) + D X i (x-y) - (D X i x + D X i x)‖^2 =
      4 * ‖D X i y‖^2 - ‖D X i (y+y)‖^2 := by
  have h₁ := parallelogram_law_with_norm ℝ (D X i (x+y) - D X i x)
    (D X i (x-y) - D X i x)
  rw [sub_sub_sub_cancel_right,
    show D X i (x+y) - D X i x + (D X i (x-y) - D X i x) =
      D X i (x+y) + D X i (x-y) - (D X i x + D X i x) by abel,
    Ddiff, Ddiff, norm_sub_rev (D X i (x-y)) (D X i x), Ddiff,
    show x+y-(x-y) = y+y by abel,add_sub_cancel_left,sub_sub_cancel] at h₁
  linarith only [h₁]

variable (hr : Tendsto (fun n => (X n).R) atTop atTop)
include hr

theorem second (x y : Space d) :
    Tendsto (fun i => D X i (x+y) + D X i (x-y) - (D X i x + D X i x)) both (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hl := (((Dlimit X hr y).pow 2).const_mul 4).sub ((Dlimit X hr (y+y)).pow 2)
  rw [doubling X hr,show 4*rate X y ^ 2 - (2*rate X y)^2 = 0 by ring] at hl
  have hh := hl.sqrt
  rw [Real.sqrt_zero] at hh
  refine hh.congr fun i => ?_
  rw [← parallelogram X i x y,Real.sqrt_sq (norm_nonneg _)]

theorem additive (x y : Space d) :
    Tendsto (fun i => D X i (x+y) - (D X i x + D X i y)) both (𝓝 0) := by
  let u := (2:ℝ)⁻¹ • (x+y)
  have hu : u+u = x+y := by
    unfold u
    rw [← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
  have hv : u-(x-u) = y := by
    rw [show u-(x-u) = u+u-x by abel,hu,add_sub_cancel_left]
  have hh := (second X hr u u).sub (second X hr u (x-u))
  rw [sub_zero] at hh
  refine hh.congr fun i => ?_
  rw [hu,sub_self,Dzero,add_zero,add_sub_cancel,hv]
  abel

#print axioms additive
end Tangent
end Sharpness.Packing.Rigid
