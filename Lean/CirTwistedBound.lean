import CirMode

/-! The uniform estimate separates the archimedean width from the arithmetic constant. -/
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

theorem scale_width (hR : 0 < R) (d : ℕ) (q : ℕ) [NeZero q] (β : ℝ) :
    (R/q)^d * ‖kernel d (R^2*β)‖ * (q:ℝ)^nu d =
      R^nu d * (width R β q)^(-nu d) := by
  have hq := NeZero.pos q
  have hz := norm_pos_iff.mpr (Z_ne (R^2*β))
  rw [kernel_norm,width,Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),
    Real.mul_rpow (by positivity) (by positivity),Real.div_rpow (by positivity) (by positivity),
    div_pow,← rpow_twice d hR.le,← rpow_twice d (by positivity : 0 ≤ (q:ℝ))]
  field_simp

theorem twist_estimate [NeZero q] (hs : Sieve (lattice B) a x n K)
    (hc : IsCoprime h (q:ℤ)) (hR : 0 < R) (β : ℝ) (hξ : ξ ∈ dual (lattice B)) :
    ‖mode B a x h q R β ξ‖ ≤
      factor d a * (K:ℝ)^nu d * R^nu d *
      ((width R β q)^(-nu d) * Real.exp (-((2*π^2/a)/(width R β q)^2 * ‖ξ‖^2))) := by
  have hq := NeZero.pos q
  have hf := factor_pos d hs.form.pos
  have ht := half_bound hs.hK hq (twist_bound hs hξ hc)
  rw [norm_identity hs.form.pos hR]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ factor d a * (R/q)^d *
    ‖kernel d (R^2*β)‖ * Real.exp (-((2*π^2/a)/(width R β q)^2 * ‖ξ‖^2)))).trans_eq ?_
  linear_combination factor d a * (K:ℝ)^nu d *
    Real.exp (-((2*π^2/a)/(width R β q)^2 * ‖ξ‖^2)) * scale_width hR d q β

#print axioms scale_width
#print axioms twist_estimate
end Sharpness.Packing.Periodic.Circle
