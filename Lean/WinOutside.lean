import WinAverage
import WinSquared

/-! Far from the window center an integrable Gaussian in space leaves an exponential factor in the center. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem reverse_line (he : ‖e‖ ≤ 1) (ht : t ∈ Set.Icc (-L) L) :
    ‖x-y‖ ≤ ‖line x e t - y‖ + L := by
  have ht' : -t ∈ Set.Icc (-L) L := ⟨neg_le_neg ht.2,neg_le.mp ht.1⟩
  have h := line_near (x:=line x e t) (y:=y) he ht'
  have h₀ : line (line x e t) e (-t) = x := by simp [line,neg_smul]
  rw [h₀] at h
  exact h

theorem exp_split (hd : 0 < δ) (hx : δ*‖y‖ ≤ ‖x-y‖)
    (hz : ‖x-y‖ ≤ 2*‖z-y‖) :
    heat π (z-y) ≤ heat (π/8*δ^2) y * heat (π/8) (x-y) := by
  rw [heat,heat,heat,← Real.exp_add,Real.exp_le_exp]
  have hi := pow_le_pow_left₀ (by positivity) hx 2
  have hj := pow_le_pow_left₀ (norm_nonneg _) hz 2
  linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le,
    mul_le_mul_of_nonneg_left hj Real.pi_pos.le]

theorem outside_stripe (h : Side f g) (h' : Side g f) (hc : Bound f C) (hC : 0 < C)
    (he : ‖e‖ ≤ 1) (hn : n ≤ 3) (hJ : 0 < J)
    (hd : 0 < δ) (hy : 2*J ≤ δ*‖y‖) (hx : δ*‖y‖ ≤ ‖x-y‖) :
    stripe e (D e (V f y) n) J x ≤ 2*J*(C * (heat (π/8*δ^2) y * heat (π/8) (x-y))) := by
  apply stripe_le ((V_smooth h h' y).cD he hn) hJ
  intro t ht
  have hz := reverse_line (x:=x) (y:=y) he ht
  exact (hc e he n hn _ y).trans (mul_le_mul_of_nonneg_left
    (exp_split (z:=line x e t) hd hx (by linarith only [hy,hx,hz])) hC.le)


#print axioms reverse_line
#print axioms exp_split
#print axioms outside_stripe
end Sharpness.Packing.Window
