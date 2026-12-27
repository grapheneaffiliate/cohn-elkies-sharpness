import WinSquare

/-! The inverse Fourier convention gives the window exactly as a forward transform. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def tile (f : Space d → ℂ) (y x : Space d) := f x * (heat π (x-y) : ℂ)

def V (f : Space d → ℂ) (y : Space d) := 𝓕⁻ (tile f y)

theorem tile_norm (f : Space d → ℂ) (y x : Space d) :
    ‖tile f y x‖ = ‖f x‖ * heat π (x-y) := by
  rw [tile,norm_mul,Complex.norm_real,Real.norm_of_nonneg (heat_pos _ _).le]

theorem tile_le (f : Space d → ℂ) (y x : Space d) : ‖tile f y x‖ ≤ ‖f x‖ := by
  rw [tile_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (heat_le Real.pi_pos.le _)

theorem tile_cont (hf : Continuous f) (y : Space d) : Continuous (tile f y) := by
  unfold tile heat
  fun_prop

theorem tile_int (hf : Continuous f) (hi : Integrable f) (y : Space d) :
    Integrable (tile f y) :=
  hi.norm.mono' (tile_cont hf y).aestronglyMeasurable (Eventually.of_forall (tile_le f y))

theorem tile_real (hf : ∀ x, (f x).im = 0) (y x : Space d) : (tile f y x).im = 0 := by
  simp [tile,Complex.mul_im,hf]

theorem V_apply (f : Space d → ℂ) (y ξ : Space d) :
    V f y ξ = ∫ x, osc x (-ξ) * tile f y x := by
  rw [V,Real.fourierInv_eq_fourier_neg,ft]



theorem V_real (hf : ∀ x, (f x).im = 0) (y ξ : Space d) :
    𝓕 (tile f y) ξ = conj (V f y ξ) := by
  have he : (fun x => conj (tile f y x)) = tile f y := by
    funext x
    apply Complex.ext <;> simp [tile_real hf]
  rw [V,← ft_conj,he]


#print axioms tile_int
#print axioms V_real
end Sharpness.Packing.Window
