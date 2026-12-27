import ExpRows

/-! Bounded increasing exponential multipliers and compatibility with a spatial shift. -/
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


def gate (n : ℕ) (x : ℝ) := min (Real.exp x) (n+1 : ℝ)

def cap (α : ℝ) (n : ℕ) (y : Space d) := gate n (α * U y)

theorem gate_mono (n : ℕ) : Monotone (gate n) :=
  fun _ _ h => min_le_min (Real.exp_le_exp.mpr h) le_rfl

theorem gate_cont (n : ℕ) : Continuous (gate n) := Real.continuous_exp.min continuous_const

theorem cap_cont (d : ℕ) (α : ℝ) (n : ℕ) : Continuous (cap α n : Space d → ℝ) :=
  (gate_cont _).comp (continuous_const.mul (continuous_norm.pow 2))

theorem cap_pos (α : ℝ) (n : ℕ) (y : Space d) : 0 < cap α n y := lt_min (Real.exp_pos _) (by positivity)

theorem cap_le (α : ℝ) (n : ℕ) (y : Space d) : cap α n y ≤ Real.exp (α*U y) :=
  min_le_left _ _

theorem cap_bound (α : ℝ) (n : ℕ) (y : Space d) : ‖cap α n y‖ ≤ (n:ℝ)+1 := by
  rw [Real.norm_of_nonneg (cap_pos _ _ _).le]
  exact min_le_right _ _

theorem cap_int {F : Space d → ℝ} (h : Integrable F) (α : ℝ) (n : ℕ) :
    Integrable (fun y => cap α n y * F y) :=
  h.bdd_mul (cap_cont d α n).aestronglyMeasurable (Eventually.of_forall (cap_bound α n))

theorem cap_prod {F : Space d × Space d → ℝ} (h : Integrable F (pairVol d)) (α : ℝ) (n : ℕ) :
    Integrable (fun z => cap α n z.1 * F z) (pairVol d) :=
  h.bdd_mul ((cap_cont d α n).comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun z => cap_bound α n z.1)

theorem gate_shift (ha : 0 ≤ a) (h : u ≤ v + a) (n : ℕ) :
    gate n u ≤ gate n v * Real.exp a := by
  rcases le_total (Real.exp v) (n+1:ℝ) with hv|hv
  · unfold gate
    rw [min_eq_left hv,← Real.exp_add]
    exact (min_le_left _ _).trans (Real.exp_le_exp.mpr h)
  unfold gate
  rw [min_eq_right hv]
  exact (min_le_right _ _).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr ha))

theorem cap_shift (hα : 0 < α) (n : ℕ) (x y : Space d) :
    cap (α/2) n x ≤ cap α n y * Real.exp (α*U (x-y)) := by
  apply gate_shift (mul_nonneg hα.le (U_nn _))
  have hh : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by simpa [norm_sub_rev] using norm_sub_le y (y-x)
  have he : U x ≤ 2*(U y+U (x-y)) := by
    unfold U
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,sq_nonneg (‖y‖-‖x-y‖)]
  linarith only [mul_le_mul_of_nonneg_left he hα.le]


#print axioms cap_int
#print axioms cap_prod
#print axioms gate_shift
#print axioms cap_shift
end Sharpness.Packing.Window
