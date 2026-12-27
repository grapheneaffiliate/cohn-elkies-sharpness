import WinOutside

/-! A line inequality valid at every base point, with a single separable error. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem all_stripes (h : Side f g) (h' : Side g f) (hs : OneSign f r)
    (p : Clamp.Budget (ShellZero f) s σ k ε L J) (hc : Bound f C) (hC : 0 < C)
    (hd : 0 < δ) (hδ : 4*δ = 2-σ) (hy : 0 < ‖y‖)
    (he : ‖axis σ y‖ ≤ 1) (hL : 2*L ≤ δ*‖y‖) (hr : 4*r < ‖y‖) (x : Space d) :
    k * stripe (axis σ y) (D (axis σ y) (V f y) 2) J x +
    ε * stripe (axis σ y) (D (axis σ y) (V f y) 0) J x ≤
    stripe (axis σ y) (D (axis σ y) (V f y) 3) L x +
      ((k+ε)*(2*J)*C)*heat (π/8*δ^2) y * heat (π/8) (x-y) := by
  have hk := p.scale
  have hε := p.bonus
  have hj := p.inner
  rcases le_total ‖x-y‖ (δ*‖y‖) with hx|hx
  · have h₀ := mul_nonneg hd.le hy.le
    have hh := mul_nonneg p.speed.le hy.le
    have hu : 4*δ*‖y‖ = (2-σ)*‖y‖ := congrArg (fun a => a*‖y‖) hδ
    refine (local_stripe h h' hs p hy he (by linarith) (by linarith)).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by positivity) (heat_pos _ _).le) (heat_pos _ _).le)
  have hh (n : ℕ) (hn : n ≤ 3) := outside_stripe h h' hc hC he hn hj hd
    (le_trans (by linarith only [p.nested] : 2*J ≤ 2*L) hL) hx
  refine (add_le_add (mul_le_mul_of_nonneg_left (hh 2 (by decide)) hk.le)
    (mul_le_mul_of_nonneg_left (hh 0 (by decide)) hε.le)).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left (Clamp.energy_nonneg _
    (by linarith only [p.outer] : -L ≤ L)))
  exact le_of_eq (by ring)

theorem threshold (hr : 0 < r) (hL : 0 < L) (hs : 0 < σ) (hd : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ y : Space d, R ≤ ‖y‖ →
      0 < ‖y‖ ∧ ‖axis σ y‖ ≤ 1 ∧ 2*L ≤ δ*‖y‖ ∧ 4*r < ‖y‖ := by
  let R := 4*r+1 + (2*L)/δ + 1/σ
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R,hR,fun y hy => ⟨hR.trans_le hy,axis_unit hs ?_,?_,?_⟩⟩
  all_goals
    unfold R at hy
    have h1 : 0 < 2*L/δ := by positivity
    have h2 : 0 < 1/σ := by positivity
  · rw [mul_comm,← div_le_iff₀ hs]
    linarith
  · rw [mul_comm δ,← div_le_iff₀ hd]
    linarith
  linarith


#print axioms all_stripes
#print axioms threshold
end Sharpness.Packing.Window
