import WinContinuous

/-! Window duality keeps the exact phase and yields the positive convolution bound. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def probe (y ξ x : Space d) := osc x (-ξ) * (heat π (x-y) : ℂ)

theorem probe_cont (y ξ : Space d) : Continuous (probe y ξ) := by
  have hc (a : Space d) : Continuous (fun x => osc x a) := osc_comp (P:=fun x => x) (Q:=fun _ => a) continuous_id' continuous_const
  have hd : Continuous (fun x : Space d => heat π (x-y)) :=
    (heat_cont π).comp (continuous_id'.sub (continuous_const (y:=y)))
  exact (hc (-ξ)).mul (Complex.continuous_ofReal.comp hd)

theorem probe_int (y ξ : Space d) : Integrable (probe y ξ) := by
  refine ((heat_int d Real.pi_pos).comp_sub_right y).mono'
    (probe_cont y ξ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [probe,norm_mul,osc_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg (heat_pos _ _).le]

theorem ft_probe (y ξ η : Space d) :
    𝓕 (probe y ξ) η = osc y (-ξ) * (osc η y * (heat π (η-ξ) : ℂ)) := by
  have he : 𝓕 (probe y ξ) η = 𝓕 (fun z : Space d => (heat π (z-y) : ℂ)) (η-ξ) := by
    rw [ft,ft]
    simp only [probe,sub_eq_add_neg,osc_sum,mul_assoc]
  rw [he,heat_shift,sub_eq_add_neg,osc_sum,osc_comm y η]
  ring

theorem dual (h : Side g f) (y ξ : Space d) :
    V f y ξ = osc y (-ξ) * conj (V g ξ y) := by
  have h₀ := pair_flip h.int (probe_int y ξ) h.cont (probe_cont y ξ)
  rw [h.hat] at h₀
  calc
    _ = (∫ x, f x * probe y ξ x) := by
      rw [V_apply]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      unfold tile probe
      ring
    _ = _ := by
      rw [h₀,← V_real h.real,ft,← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only
      rw [ft_probe,tile]
      ring

theorem dual_norm (h : Side g f) (y ξ : Space d) : ‖V f y ξ‖ = ‖V g ξ y‖ := by
  rw [dual h,norm_mul,osc_norm,one_mul,Complex.norm_conj]

theorem V_bound (h : Side g f) (y ξ : Space d) :
    ‖V f y ξ‖ ≤ ∫ x, ‖g x‖ * heat π (x-ξ) := by
  rw [dual_norm h,V,Real.fourierInv_eq_fourier_neg]
  simpa only [tile_norm] using Real.norm_fourier_le_integral_norm (tile g ξ) (-y)


#print axioms dual
#print axioms dual_norm
#print axioms V_bound
end Sharpness.Packing.Window
