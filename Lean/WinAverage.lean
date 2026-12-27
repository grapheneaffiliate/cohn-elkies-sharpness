import WinPin

/-! Integrate the translated line segments without changing the energy of any spatial slice. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


variable {F : Space d → ℝ}

theorem stripe_average (hc : Continuous F) (hi : Integrable (fun x => F x ^ 2))
    (hL : 0 < L) (e : Space d) :
    Integrable (stripe e F L) ∧
      (∫ x, stripe e F L x) = 2*L * ∫ x, F x ^ 2 := by
  let μ := volume.restrict (Set.Ioc (-L) L)
  let U := fun (t : ℝ) (x : Space d) => F (line x e t)^2
  have hc' : Continuous (Function.uncurry U) := by
    have h₁ : Continuous (fun z : ℝ × Space d => line z.2 e z.1) :=
      continuous_snd.add (continuous_fst.smul (continuous_const (y:=e)))
    exact (hc.comp h₁).pow 2
  have hh (t : ℝ) : Integrable (U t) := hi.comp_add_right (t • e)
  have hh' : Integrable (fun t => ∫ x, ‖U t x‖) μ := by
    have he (t : ℝ) : (∫ x, ‖U t x‖) = ∫ x, ‖F x^2‖ :=
      integral_add_right_eq_self (fun x => ‖F x^2‖) (t • e)
    simp only [he]
    exact continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hU : Integrable (Function.uncurry U) (μ.prod volume) :=
    (integrable_prod_iff hc'.aestronglyMeasurable).mpr ⟨Eventually.of_forall hh,hh'⟩
  have h₀ : stripe e F L = fun x => ∫ t, U t x ∂μ := by
    funext x
    rw [stripe,Clamp.energy,intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  rw [h₀]
  refine ⟨hU.integral_prod_right,?_⟩
  rw [← integral_integral_swap hU]
  have he (t : ℝ) : (∫ x, U t x) = ∫ x, F x ^ 2 :=
    integral_add_right_eq_self (fun x => F x ^ 2) (t • e)
  simp only [he,μ,setIntegral_const,Real.volume_real_Ioc,smul_eq_mul]
  rw [max_eq_left (by linarith)]
  ring

theorem stripe_le (hc : Continuous F) (hL : 0 < L)
    (hb : ∀ t ∈ Set.Icc (-L) L, F (line x e t)^2 ≤ B) :
    stripe e F L x ≤ 2*L*B := by
  have ht : Continuous (line x e) := continuous_const.add (continuous_id'.smul continuous_const)
  have hi : IntervalIntegrable (fun t => F (line x e t)^2) volume (-L) L :=
    ((hc.comp ht).pow 2).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on (by linarith : -L ≤ L) hi
    (continuous_const.intervalIntegrable _ _) hb
  rw [intervalIntegral.integral_const,smul_eq_mul,show L - -L = 2*L by ring] at h
  exact h


#print axioms stripe_average
#print axioms stripe_le
end Sharpness.Packing.Window
