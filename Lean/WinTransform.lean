import WinDual
import WinReal
import WinShift

/-! Absolute Fourier moments for each window and inversion at every spatial point. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem V_smooth (h : Side f g) (h' : Side g f) (y : Space d) : Smooth (V f y) := by
  have hc : Continuous (V f y) :=
    V_comp h.cont h.int (continuous_const (y:=y)) continuous_id'
  have hi := shifted h'.cont.norm (heat_cont π) h'.int.norm (heat_int d Real.pi_pos)
  have hj := shifted_moment h'.cont.norm (heat_cont π) h'.int.norm (heat_int d Real.pi_pos)
    (fun x => norm_nonneg _) (fun x => (heat_pos _ _).le) h'.mom.third
    (heat_moment d 3 Real.pi_pos)
  refine ⟨hc,hi.integral_prod_right.mono' hc.aestronglyMeasurable
    (Eventually.of_forall (V_bound h' y)),?_⟩
  have hk : Continuous (fun x => ‖x‖^3 * ‖V f y x‖) := (continuous_norm.pow 3).mul hc.norm
  refine hj.integral_prod_right.mono' hk.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (by positivity),integral_const_mul]
  exact mul_le_mul_of_nonneg_left (V_bound h' y ξ) (by positivity)

theorem tile_hat (h : Side f g) (h' : Side g f) (y : Space d) :
    Integrable (𝓕 (tile f y)) := by
  have hc := Sharpness.continuous_fourier (tile_int h.cont h.int y)
  refine (V_smooth h h' y).int.norm.mono' hc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [V_real h.real,Complex.norm_conj]

theorem recover (h : Side f g) (h' : Side g f) (y : Space d) : 𝓕 (V f y) = tile f y :=
  funext fun _ => (tile_int h.cont h.int y).fourier_fourierInv_eq (tile_hat h h' y)
    (tile_cont h.cont y).continuousAt

theorem V_hreal (h : Side f g) (h' : Side g f) (y x : Space d) :
    (𝓕 (V f y) x).im = 0 := by rw [recover h h']; exact tile_real h.real y x

theorem V_square (h : Side f g) (h' : Side g f) (y : Space d) :
    (∫ ξ, ‖V f y ξ‖^2) = ∫ x, ‖f x‖^2 * heat (π+π) (x-y) := by
  have ht := parseval (tile_int h.cont h.int y) (tile_cont h.cont y) (tile_hat h h' y)
  simp only [V_real h.real,Complex.norm_conj,tile_norm,mul_pow] at ht
  simpa only [heat_add,sq] using ht


#print axioms V_smooth
#print axioms recover
#print axioms V_square
end Sharpness.Packing.Window
