import WinPin

/-! All spatial squared derivatives are integrable, uniformly in the window center. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def Bound (f : Space d → ℂ) (C : ℝ) :=
  ∀ e : Space d, ‖e‖ ≤ 1 → ∀ n ≤ 3, ∀ x y : Space d,
    (D e (V f y) n x)^2 ≤ C * heat π (x-y)

theorem bound (h : Side f g) (h' : Side g f) : ∃ C : ℝ, 0 < C ∧ Bound f C := by
  obtain ⟨C,hC,hc⟩ := gaussian_D h h'
  refine ⟨C^2,by positivity,fun e he n hn x y => ?_⟩
  have hv := pow_le_pow_left₀ (abs_nonneg _) (hc e he n hn x y) 2
  rw [sq_abs,mul_pow,show heat (π/2) (x-y) ^ 2 = heat π (x-y) by
    rw [sq,← heat_add,add_halves]] at hv
  exact hv

theorem D_sq_int (h : Side f g) (h' : Side g f) (he : ‖e‖ ≤ 1) (hn : n ≤ 3) (y : Space d) :
    Integrable (fun x => D e (V f y) n x ^ 2) := by
  obtain ⟨C,_,hc⟩ := bound h h'
  refine (((heat_int d Real.pi_pos).comp_sub_right y).const_mul C).mono'
    (((V_smooth h h' y).cD he hn).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hc _ he _ hn x y

theorem D_square (h : Side f g) (h' : Side g f) (he : ‖e‖ ≤ 1) (hn : n ≤ 3) (y : Space d) :
    (∫ x, D e (V f y) n x ^ 2) = ∫ ξ, ‖mono e (V f y) n ξ‖ ^ 2 := by
  have hv := V_smooth h h' y
  refine Eq.trans ?_ (parseval (hv.mono_int he hn) (mono_cont hv.cont _ _) (jet_int h h' he hn y))
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← sq_abs (D _ _ _ _),D_norm h h' he hn]
  rfl


#print axioms bound
#print axioms D_sq_int
#print axioms D_square
end Sharpness.Packing.Window
