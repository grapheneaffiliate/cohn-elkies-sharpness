import WinOsc

/-! An L¹ pairing and inversion give exactly the two squared norms needed here. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem conj_int (hf : Integrable f) (hc : Continuous f) :
    Integrable (fun x => conj (f x)) := by
  exact hf.norm.mono' (by fun_prop) (Eventually.of_forall fun _ => (RCLike.norm_conj _).le)

theorem c_square (z : ℂ) : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem parseval (hf : Integrable f) (hc : Continuous f) (hi : Integrable (𝓕 f)) :
    (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have hc' := Sharpness.continuous_fourier hf
  have he := pair_flip hf (conj_int hi hc') hc (by fun_prop)
  have ht (x : Space d) : 𝓕 (fun x => conj (𝓕 f x)) x = conj (f x) := by
    rw [ft_conj,hf.fourierInv_fourier_eq hi hc.continuousAt]
  simp only [ht,c_square,integral_complex_ofReal] at he
  exact Complex.ofReal_inj.mp he

theorem heat_self (x : Space d) : 𝓕 (fun z : Space d => (heat π z : ℂ)) x = heat π x := by
  have he : (fun z : Space d => (heat π z : ℂ)) = ThetaPhase.gaussian (π:ℂ) := by
    funext z
    simp only [heat,ThetaPhase.gaussian,Complex.ofReal_exp,Complex.ofReal_mul,
      Complex.ofReal_neg,Complex.ofReal_pow]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [he,fourier_gauss (by simpa using Real.pi_pos),div_self hp,Complex.one_cpow,one_mul,
    sq,mul_div_cancel_right₀ _ hp,← he]

theorem heat_shift (y ξ : Space d) :
    𝓕 (fun z : Space d => (heat π (z-y) : ℂ)) ξ = osc y ξ * (heat π ξ : ℂ) := by
  rw [← heat_self ξ,ft,ft,← integral_const_mul,
    ← integral_add_right_eq_self (fun z => osc z ξ * (heat π (z-y) : ℂ)) y]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [osc_add,add_sub_cancel_right]
  ring


#print axioms parseval
#print axioms heat_self
#print axioms heat_shift
end Sharpness.Packing.Window
