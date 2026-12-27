import CirFactor

/-! Sharp center estimate and uniform bound for every noncentral Fourier mode. -/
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

theorem half_bound (hK : 0 < K) (hq : 0 < q)
    (h : t^2 ≤ (K:ℝ)^d * (q:ℝ)^d) :
    t ≤ (K:ℝ) ^ nu d * (q:ℝ) ^ nu d := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,rpow_twice d (by positivity),rpow_twice d (by positivity)]
  exact h

variable [NeZero q]

theorem center_identity (ha : 0 < a) (hR : 0 < R) (β : ℝ) :
    mode B a x 0 1 R β 0 = (↑(factor d a * R^d) : ℂ) * kernel d (R^2*β) := by
  rw [mode,ft_param ha hR,center_one]
  simp [chi,wave_zero,gaussian]

theorem norm_identity (ha : 0 < a) (hR : 0 < R) (β : ℝ) (ξ : Space d) :
    ‖mode B a x h q R β ξ‖ =
      factor d a * (R/q)^d * ‖kernel d (R^2*β)‖ *
        Real.exp (-((2*π^2/a)/(width R β q)^2 * ‖ξ‖^2)) * ‖gaussSum B a x h q ξ‖ := by
  have hf := factor_pos d ha
  have hq := NeZero.pos q
  rw [mode_norm,ft_param ha hR,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < factor d a * (R/q)^d),gaussian_abs,inv_re ha hR]

theorem center_estimate (hs : Sieve (lattice B) a x n K)
    (hc : IsCoprime h (q:ℤ)) (hR : 0 < R) (β : ℝ) :
    ‖mode B a x h q R β 0‖ ≤ factor d a * R^d * ((q:ℝ)^(-nu d)) * ‖kernel d (R^2*β)‖ := by
  have hq := NeZero.pos q
  have hf := factor_pos d hs.form.pos
  have ht : ‖gaussSum B a x h q 0‖ ≤ (q:ℝ)^nu d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rpow_twice d (by positivity)]
    exact hs.center_bound hc
  rw [norm_identity hs.form.pos hR,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,neg_zero,
    Real.exp_zero,mul_one]
  refine (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ factor d a * (R/q)^d * ‖kernel d (R^2*β)‖)).trans_eq ?_
  rw [Real.rpow_neg (by positivity),div_pow,← rpow_twice d (by positivity : 0 ≤ (q:ℝ))]
  field_simp

#print axioms half_bound
#print axioms center_identity
#print axioms norm_identity
#print axioms center_estimate
end Sharpness.Packing.Periodic.Circle
