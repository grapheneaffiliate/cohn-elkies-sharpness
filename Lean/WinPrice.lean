import WinNormalize

/-! Convert the symbol inequality to a symmetric mixed moment with a strictly positive diagonal term. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem normalize_scalar {P z q M N : ℝ} (hu : 0 < u) (hP : 0 < P) (hL : 0 < L)
    (hz : 0 ≤ z) (hq : q^2 ≤ u*v) (hB : 2*L*P^6 * B = σ^6)
    (hw : P^2*s*L ≤ k*σ^2*J)
    (h₄ : (σ*u)^4 * M = P^4 * (q^4*z)) (h₆ : (σ*u)^6 * N = P^6 * (q^6*z)) :
    ((s*u-v)*q^4 + (B*ε*(2*J))*u^5)*z ≤
      B*u^5*(k*(2*J*M) + ε*(2*J*z) - 2*L*N) := by
  have hw' := mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ 2*P^4*u^2*q^4*z)
  have hq' := mul_le_mul_of_nonneg_right hq
    (by positivity : 0 ≤ 2*L*P^6*q^4*z)
  have hm := congrArg (fun a => a * (k*(2*J)*(σ*u)^2)) h₄
  have hn := congrArg (fun a => a * (2*L)) h₆
  have hp := congrArg (fun a => a * (ε*(2*J)*u^6*z)) hB
  apply le_of_mul_le_mul_left _ (show 0 < 2*L*P^6*u by positivity)
  rw [show 2*L*P^6*u * (B*u^5*(k*(2*J*M) + ε*(2*J*z) - 2*L*N)) =
    (2*L*P^6*B)*u^6*(k*(2*J*M) + ε*(2*J*z) - 2*L*N) by ring,hB]
  linarith only [hm,hn,hp,hw',hq']

def price (σ L : ℝ) := σ^6/(2*L*(2*π)^6)

theorem price_pos (hs : 0 < σ) (hL : 0 < L) : 0 < price σ L := by unfold price;positivity

theorem price_row (p : Clamp.Budget (ShellZero f) s σ k ε L J)
    (hy : 0 < ‖y‖) (ξ : Space d) :
    row f s (price σ L*ε*(2*J)) y ξ ≤
      price σ L * (U y)^5 * raw f σ k ε L J y ξ := by
  have h₄ := axis_symbol p.speed hy (V f y) 2 ξ
  have h₆ := axis_symbol p.speed hy (V f y) 3 ξ
  have hL := p.outer
  have hh : 2*L*(2*π)^6 * price σ L = σ^6 :=
    mul_div_cancel₀ _ (by positivity)
  exact normalize_scalar (ε:=ε) (pow_pos hy 2) (by positivity) p.outer
    (sq_nonneg ‖V f y ξ‖) (inner_sq y ξ) hh p.weight h₄ h₆


#print axioms normalize_scalar
#print axioms price_row
end Sharpness.Packing.Window
