import DilOsc

/-! The optimizer has a quadratic symmetric difference bound uniform in spatial position. -/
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

theorem avg_symmetric (hd : 5 ≤ d) (i : Fin d) (hc : Continuous f) (hi : Integrable f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r v : ℝ), 0 ≤ r → |v| ≤ 1/2 →
      avg f (frame d i) ((1+v)*r) + avg f (frame d i) ((1-v)*r) -
        2 * avg f (frame d i) r ≤ C*v^2 := by
  obtain ⟨C,hC,h⟩ := wave_symmetric hd i
  have hn : 0 ≤ ∫ w, ‖f w‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨C*(∫ w, ‖f w‖),by positivity,fun r v hr hv => ?_⟩
  let F (t : ℝ) (w : Space d) := wave (frame d i) (t*freq w) * (f w).re
  have hF (t : ℝ) : Integrable (F t) := wave_integrable hc hi i t
  let p := (1+v)*r
  let q := (1-v)*r
  change (∫ w, F p w) + (∫ w, F q w) - 2 * (∫ w, F r w) ≤ _
  rw [← integral_add (hF p) (hF q),← integral_const_mul,
    ← integral_sub (f:=fun w => F p w + F q w) ((hF p).add (hF q)) ((hF r).const_mul 2),
    mul_right_comm C,← integral_const_mul]
  refine integral_mono (((hF p).add (hF q)).sub ((hF r).const_mul 2))
    (hi.norm.const_mul (C*v^2)) ?_
  intro w
  change F p w+F q w - 2*F r w ≤ C*v^2*‖f w‖
  unfold F p q
  rw [mul_assoc (1+v),mul_assoc (1-v),← add_mul,← mul_assoc 2,← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (h _ _ (mul_nonneg hr (freq_nn w)) hv) (Complex.abs_re_le_norm _)
    (abs_nonneg _) (by positivity)

def Smooth (f : Space d → ℂ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, |v| ≤ 1/2 → ∀ x : Space d,
    (f ((1+v) • x)).re + (f ((1-v) • x)).re - 2*(f x).re ≤ C*v^2

theorem smooth (hd : 5 ≤ d) (hf : IntegrableOptimizer r f) : Smooth f := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨C,hC,h⟩ := avg_symmetric hd i hf.contHat hf.intHat
  have hp : Function.IsRadial (𝓕 (𝓕 f)) := by rw [hf.inversion];exact hf.radial
  have he (x : Space d) : avg (𝓕 f) (frame d i) ‖x‖ = vol d 1 * (f x).re := by
    rw [← radial_mean hf.contHat hf.intHat hf.realHat hp,hf.inversion,value hf.radial]
  refine ⟨C/vol d 1,div_nonneg hC (vpos d).le,fun v hv x => ?_⟩
  have h₁ := he ((1+v) • x)
  have h₂ := he ((1-v) • x)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [(abs_le.mp hv).1] : 0 ≤ 1+v)] at h₁
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [(abs_le.mp hv).2] : 0 ≤ 1-v)] at h₂
  rw [div_mul_eq_mul_div,le_div_iff₀ (vpos d)]
  have hh := h ‖x‖ v (norm_nonneg _) hv
  rw [h₁,h₂,he] at hh
  linarith only [hh]

#print axioms avg_symmetric
#print axioms smooth
end Sharpness.Packing.Periodic.Dilation
