import ExpMoments

/-! Both signed rows and all their individual terms are absolutely integrable. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {α β p q : ℝ}
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def mixedTerm (f : Space d → ℂ) (z : Space d × Space d) :=
  U z.1 * Z z.1 z.2 * mass f z.1 z.2

theorem mixed_le (y ξ : Space d) : U y * Z y ξ ≤ (U y)^5 + (U ξ)^5 := by
  have hy := U_nn y
  have hx := U_nn ξ
  refine (mul_le_mul_of_nonneg_left (Z_le y ξ) hy).trans ?_
  rcases le_total (U y) (U ξ) with h|h
  · calc
      _ ≤ U ξ * ((U ξ)^2*(U ξ)^2) := by gcongr
      _ = (U ξ)^5 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ U y * ((U y)^2*(U y)^2) := by gcongr
    _ = (U y)^5 := by ring
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

theorem mixed_int (h : Side f g) (h' : Side g f) : Integrable (mixedTerm f) (pairVol d) := by
  have hU : Continuous (fun z : Space d × Space d => U z.1) := continuous_fst.norm.pow 2
  have hI : Continuous (fun z : Space d × Space d => ⟪z.2,z.1⟫) :=
    continuous_snd.inner continuous_fst
  have hc : Continuous (mixedTerm f) := (hU.mul (hI.pow 4)).mul (mass_cont h)
  have hi := (fifth_int h h').add (fifth_int h' h).swap
  refine hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  change ‖U z.1 * Z z.1 z.2 * mass f z.1 z.2‖ ≤
    U z.1^5 * mass f z.1 z.2 + U z.2^5 * mass g z.2 z.1
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (U_nn _) (Z_nn _ _)) (mass_nn _ _ _)),
    ← mass_comm h' z.1 z.2,← add_mul]
  exact mul_le_mul_of_nonneg_right (mixed_le _ _) (mass_nn _ _ _)

theorem row_int (h : Side f g) (h' : Side g f) (s c : ℝ) :
    Integrable (fun z : Space d × Space d => row f s c z.1 z.2) (pairVol d) := by
  have hi := (((mixed_int h h').const_mul s).sub (mixed_int h' h).swap).add
    ((fifth_int h h').const_mul c)
  refine hi.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,Prod.fst_swap,Prod.snd_swap,mixedTerm,row]
  rw [← Z_comm z.1 z.2,← mass_comm h' z.1 z.2]
  ring


#print axioms mixed_le
#print axioms mixed_int
#print axioms row_int
end Sharpness.Packing.Window
