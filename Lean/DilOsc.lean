import DilSecond

/-! Uniform quadratic cancellation for the spherical average under reciprocal changes of scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Dilation
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}


open Rigid HalfMass
open _root_.Sharpness.Packing.Periodic.Circle
variable {P : Params} {n m q N : ℕ}
variable {u v H M D C₀ : ℝ} {S K : Finset (Space d)}
variable {φ ψ : 𝓢(Space d,ℂ)}

open Angular

theorem wave_symmetric (hd : 5 ≤ d) (i : Fin d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a v : ℝ), 0 ≤ a → |v| ≤ 1/2 →
      |wave (frame d i) ((1+v)*a) + wave (frame d i) ((1-v)*a) -
        2 * wave (frame d i) a| ≤ C*v^2 := by
  obtain ⟨C,hC,h⟩ := global_bend hd i
  refine ⟨2*(4*C),by positivity,fun a v ha hv => ?_⟩
  have h₁ (t : ℝ) : HasDerivAt (fun u : ℝ => wave (frame d i) (u*a))
      (slope (frame d i) (t*a)*a) t := by
    simpa only [Function.comp_def,one_mul] using!
      (dwave (unit i) (t*a)).comp t ((hasDerivAt_id' t).mul_const a)
  have h₂ (t : ℝ) : HasDerivAt (fun u : ℝ => slope (frame d i) (u*a)*a)
      (bend (frame d i) (t*a)*a*a) t := by
    simpa only [Function.comp_def,one_mul] using!
      ((dslope (unit i) (t*a)).comp t ((hasDerivAt_id' t).mul_const a)).mul_const a
  have hh (t : ℝ) (ht : t ∈ Set.Icc (1/2:ℝ) (3/2)) :
      |bend (frame d i) (t*a)*a*a| ≤ 4*C := by
    have ht' : 1/2 ≤ t := ht.1
    have ht'' : 0 ≤ t := by linarith
    have hz := h (t*a) (mul_nonneg ht'' ha)
    rw [show (t*a)^2 * bend (frame d i) (t*a) = t^2*(bend (frame d i) (t*a)*a*a)
      by ring,abs_mul,abs_of_nonneg (sq_nonneg _)] at hz
    have h₃ : 1/4 ≤ t^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h₃ (abs_nonneg (bend (frame d i) (t*a)*a*a))]
  simpa only [one_mul] using second_diff h₁ h₂ hh (by positivity) hv

theorem wave_integrable (hc : Continuous f) (hi : Integrable f) (i : Fin d) (t : ℝ) :
    Integrable (fun w => wave (frame d i) (t*freq w) * (f w).re) := by
  have hw : Continuous (wave (frame d i)) :=
    continuous_iff_continuousAt.mpr fun t => (dwave (unit i) t).continuousAt
  have hf : Continuous (freq (d:=d)) := by unfold freq;fun_prop
  refine (hi.norm.const_mul (vol d 1)).mono' (by fun_prop) (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (abs_wave _ _) (Complex.abs_re_le_norm _) (abs_nonneg _) (vpos d).le

#print axioms wave_symmetric
#print axioms wave_integrable
end Sharpness.Packing.Periodic.Dilation
