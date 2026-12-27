import WinEstimate

/-! The joint squared window has finite zeroth and fifth moments in both coordinates. -/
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


def density2 (f : Space d → ℂ) (x : Space d) := ‖f x‖^2

theorem density2_cont (hf : Continuous f) : Continuous (density2 f) := hf.norm.pow 2

theorem density2_int (h : Side f g) (h' : Side g f) : Integrable (density2 f) :=
  sq_int h.cont h.int (by rw [h.hat];exact h'.int)

theorem mass_cont (h : Side f g) : Continuous (fun z : Space d × Space d => mass f z.1 z.2) :=
  (V_cont h.cont h.int).norm.pow 2

theorem slice_int (h : Side f g) (h' : Side g f) (y : Space d) : Integrable (mass f y) := by
  have hv := V_smooth h h' y
  exact sq_int hv.cont hv.int (by rw [recover h h' y];exact tile_int h.cont h.int _)

theorem powered_int (h : Side f g) (h' : Side g f) (n : ℕ)
    (hi : Integrable (fun x => ‖x‖^n * density2 f x)) :
    Integrable (fun z : Space d × Space d => ‖z.1‖^n * mass f z.1 z.2) (pairVol d) := by
  have hv := shifted_moment (density2_cont h.cont) (heat_cont (π+π)) (density2_int h h')
    (heat_int d (by positivity : 0 < π+π)) (fun x => sq_nonneg ‖f x‖)
    (fun x => (heat_pos _ _).le) hi (heat_moment d n (by positivity))
  have hc : Continuous (fun z : Space d × Space d => ‖z.1‖^n * mass f z.1 z.2) :=
    (continuous_fst.norm.pow n).mul (mass_cont h)
  have hs (y : Space d) : Integrable (fun ξ => ‖y‖^n * mass f y ξ) :=
    (slice_int h h' y).const_mul (‖y‖^n)
  have he (y : Space d) : (∫ ξ, ‖‖y‖^n * mass f y ξ‖) =
      ∫ x : Space d, ‖y‖^n * (density2 f x * heat (π+π) (x-y)) := by
    simp only [norm_mul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) n),
      Real.norm_of_nonneg (sq_nonneg _),integral_const_mul,mass,density2,V_square h h']
  have hj : Integrable (fun y => ∫ ξ, ‖‖y‖^n * mass f y ξ‖) := by
    simp only [he]
    exact hv.integral_prod_right
  exact (integrable_prod_iff (μ:=volume) (ν:=volume) hc.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall hs,hj⟩

theorem mass_int (h : Side f g) (h' : Side g f) :
    Integrable (fun z : Space d × Space d => mass f z.1 z.2) (pairVol d) := by
  simpa only [pow_zero,one_mul] using powered_int h h' 0
    (by simpa only [pow_zero,one_mul] using density2_int h h')

theorem fifth_int (h : Side f g) (h' : Side g f) :
    Integrable (fun z : Space d × Space d => (U z.1)^5 * mass f z.1 z.2) (pairVol d) := by
  simp only [U,← pow_mul]
  exact powered_int h h' (2*5) h.mom.tenth


#print axioms slice_int
#print axioms powered_int
#print axioms mass_int
#print axioms fifth_int
end Sharpness.Packing.Window
