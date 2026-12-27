import WinHeatBounds
import WinIdentities

/-! Uniform Gaussian bounds for all four weighted derivatives. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem gaussian_D (h : Side f g) (h' : Side g f) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : Space d, ‖e‖ ≤ 1 → ∀ n ≤ 3, ∀ x y : Space d,
      |D e (V f y) n x| ≤ C * heat (π/2) (x-y) := by
  obtain ⟨M,hM,hm⟩ := (regular h').bound
  obtain ⟨K,hK,hk⟩ := heat_bounds d
  refine ⟨8*M*K,by positivity,fun e he n hn x y => ?_⟩
  let B := K * heat (π/2) (x-y)
  have hB : 0 ≤ M*B := mul_nonneg hM.le (mul_nonneg hK.le (heat_pos _ _).le)
  have ht (u : ℝ) (hu : |u| ≤ B) (m : ℕ) (hl : m ≤ 3) :
      -(M*B) ≤ D e g m x * u ∧ D e g m x * u ≤ M*B := by
    rw [← abs_le,abs_mul]
    exact mul_le_mul (hm _ he _ hl _) hu (abs_nonneg _) hM.le
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hk e he (x-y)
  obtain ⟨e₁,e₂,e₃⟩ := product_formula h h' he x y
  rw [show 8*M*K*heat (π/2) (x-y) = 8*(M*B) by unfold B; ring]
  interval_cases n
  · rw [D_start h h',abs_le]
    constructor <;> linarith only [ht _ h₀ 0 (by decide),hB]
  · rw [e₁,abs_le]
    constructor <;> linarith only [ht _ h₀ 1 (by decide),ht _ h₁ 0 (by decide),hB]
  · rw [e₂,abs_le]
    constructor <;> linarith only [ht _ h₀ 2 (by decide),ht _ h₁ 1 (by decide),
      ht _ h₂ 0 (by decide),hB]
  rw [e₃,abs_le]
  constructor <;> linarith only [ht _ h₀ 3 (by decide),ht _ h₁ 2 (by decide),
    ht _ h₂ 1 (by decide),ht _ h₃ 0 (by decide)]

theorem abs_of_real (z : ℂ) (h : z.im = 0) : |z.re| = ‖z‖ := by
  have hz : (z.re : ℂ) = z := by apply Complex.ext <;> simp [h]
  rw [← Real.norm_eq_abs,← Complex.norm_real,hz]

theorem D_norm (h : Side f g) (h' : Side g f) (he : ‖e‖ ≤ 1) (hn : n ≤ 3) (x y : Space d) :
    |D e (V f y) n x| = ‖jetVal e (V f y) n x‖ :=
  abs_of_real _ ((V_smooth h h' y).real he (V_hreal h h' y) hn x)

theorem jet_int (h : Side f g) (h' : Side g f) (he : ‖e‖ ≤ 1) (hn : n ≤ 3) (y : Space d) :
    Integrable (jetVal e (V f y) n) := by
  obtain ⟨C,_,hc⟩ := gaussian_D h h'
  apply (((heat_int d (half_pos Real.pi_pos)).comp_sub_right y).const_mul C).mono'
    ((V_smooth h h' y).continuous he hn).aestronglyMeasurable
  exact Eventually.of_forall fun x => (D_norm h h' he hn x y).symm.trans_le (hc e he n hn x y)


#print axioms gaussian_D
#print axioms D_norm
#print axioms jet_int
end Sharpness.Packing.Window
