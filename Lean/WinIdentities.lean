import WinEnvelope

/-! Identification of the second and third weighted derivatives at every spatial point. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem tile_re (f : Space d → ℂ) (x y : Space d) :
    (tile f y x).re = (f x).re * heat π (x-y) := by simp [tile,Complex.mul_re]

theorem D_zero (h : Side g f) (e x : Space d) :
    D e g 0 x = (f x).re := by rw [D,jetVal_zero,h.hat]

theorem D_start (h : Side f g) (h' : Side g f) (e x y : Space d) :
    D e (V f y) 0 x = D e g 0 x * heat π (x-y) := by
  rw [D_zero h',D,jetVal_zero,recover h h',tile_re]

theorem product_formula (h : Side f g) (h' : Side g f) (he : ‖e‖ ≤ 1) (x y : Space d) :
    D e (V f y) 1 x = D e g 1 x * heat π (x-y) + D e g 0 x * H₁ e (x-y) ∧
    D e (V f y) 2 x =
      D e g 2 x * heat π (x-y) + 2*(D e g 1 x * H₁ e (x-y)) +
        D e g 0 x * H₂ e (x-y) ∧
    D e (V f y) 3 x =
      D e g 3 x * heat π (x-y) + 3*(D e g 2 x * H₁ e (x-y)) +
        3*(D e g 1 x * H₂ e (x-y)) + D e g 0 x * H₃ e (x-y) := by
  have p := (V_smooth h h' y).jet he x
  have q := product_jet ((regular h').jet he x) (shifted_jet x e y)
  have hr := jet_unique p q (fun t => D_start h h' e (line x e t) y)
  simpa only [line,zero_smul,add_zero] using
    And.intro (congrFun hr.1 (0:ℝ))
      (And.intro (congrFun hr.2.1 (0:ℝ)) (congrFun hr.2.2 (0:ℝ)))


#print axioms D_start
#print axioms product_formula
end Sharpness.Packing.Window
