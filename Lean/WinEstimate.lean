import WinPrice

/-! For large centers the signed row is bounded by a Gaussian independent of either moment cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


structure Estimate (f : Space d → ℂ) (s c R b C : ℝ) : Prop where
  rate : 0 < s
  diag : 0 < c
  radius : 0 < R
  decay : 0 < b
  factor : 0 ≤ C
  upper : ∀ y : Space d, R ≤ ‖y‖ → Integrable (row f s c y) →
    (∫ ξ, row f s c y ξ) ≤ C * heat b y

theorem estimate (h : Side f g) (h' : Side g f) (hs : Rate (ShellZero f) s) :
    ∃ c R b C, Estimate f s c R b C := by
  obtain ⟨σ,k,ε,L,J,p⟩ := hs
  obtain ⟨r,hr,hs⟩ := h.sign
  obtain ⟨M,hM,hm⟩ := bound h h'
  let δ := (2-σ)/4
  have hd : 0 < δ := div_pos (sub_pos.mpr p.slack) (by norm_num)
  have hδ : 4*δ = 2-σ := by unfold δ;ring
  obtain ⟨R,hR,ht⟩ := threshold (d:=d) hr p.outer p.speed hd
  let a := π/8*δ^2
  have ha : 0 < a := by unfold a;positivity
  obtain ⟨K,hK,hk⟩ := heat_absorb ha 10
  let B := (k+ε)*(2*J)*M * (∫ z : Space d, heat (π/8) z)
  have hp := price_pos p.speed p.outer
  have hε := p.bonus
  have hj := p.inner
  have h₀ := p.scale
  have hB : 0 ≤ B := mul_nonneg (by positivity) (integral_nonneg fun z => (heat_pos _ _).le)
  refine ⟨price σ L*ε*(2*J),R,a/2,price σ L*B*K,
    p.pos,by positivity,hR,half_pos ha,by positivity,?_⟩
  intro y hy hi
  obtain ⟨h₁,he,h₂,h₃⟩ := ht y hy
  have hu : 0 ≤ price σ L * (U y)^5 := mul_nonneg hp.le (pow_nonneg (U_nn _) _)
  refine (integral_mono hi (((raw_int h h' he k ε L J).1).const_mul
    (price σ L*(U y)^5)) (price_row p h₁)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (raw_row h h' hs p hm hM hd hδ h₁ he h₂ h₃) hu).trans ?_
  have hv : (U y)^5 * heat a y ≤ K * heat (a/2) y := by
    rw [U,← pow_mul]
    exact hk _ (norm_nonneg _)
  change price σ L * U y ^ 5 * (B * heat a y) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg hp.le hB)]


#print axioms estimate
end Sharpness.Packing.Window
