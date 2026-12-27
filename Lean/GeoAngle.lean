import Sharpness.CEContactFamily
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Invariant measures of directions, using the unit ball. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

open scoped Pointwise
abbrev μ (d : ℕ) : Measure (Space d) := volume.restrict (ball 0 1)
def proj (e x : Space d) : ℝ := ⟪e,x⟫ / ‖x‖

theorem proj_meas (e : Space d) : Measurable (proj e) := by
  unfold proj
  fun_prop

theorem proj_le (e x : Space d) : |proj e x| ≤ ‖e‖ := by
  by_cases he : x = 0
  · simp [proj,he]
  rw [proj,abs_div,abs_norm]
  exact (div_le_iff₀ (norm_pos_iff.mpr he)).mpr (abs_real_inner_le_norm _ _)

theorem rotate (g : Space d ≃ₗᵢ[ℝ] Space d) (a : Space d → ℝ) :
    (∫ x, a x ∂μ d) = ∫ x, a (g x) ∂μ d := by
  have h := g.measurePreserving.setIntegral_image_emb g.toHomeomorph.measurableEmbedding a
    (ball 0 1)
  rw [g.image_ball,map_zero] at h
  exact h

theorem proj_rotate (g : Space d ≃ₗᵢ[ℝ] Space d) (e x : Space d) :
    proj (g e) (g x) = proj e x := by
  unfold proj
  rw [g.inner_map_map,g.norm_map]

theorem cross_zero {e v : Space d} (ho : ⟪e,v⟫ = 0) :
    (∫ x, Real.sin (proj e x) * proj v x ∂μ d) = 0 := by
  let g := (Submodule.span ℝ {e}).reflection
  have he : g e = e := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self e)
  have hv : g v = -v := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ho)
  have hp (x : Space d) : proj e (g x) = proj e x := by
    nth_rw 1 [← he]
    exact proj_rotate g e x
  have hq (x : Space d) : proj v (g x) = -proj v x := by
    have h := proj_rotate g v x
    rw [hv,proj,inner_neg_left,neg_div,← proj] at h
    linarith
  have h := rotate g (fun x => Real.sin (proj e x) * proj v x)
  simp only [hp,hq,mul_neg,integral_neg] at h
  linarith

def wave (e : Space d) (t : ℝ) := ∫ x, Real.cos (t * proj e x) ∂μ d
def slope (e : Space d) (t : ℝ) := ∫ x, -Real.sin (t * proj e x) * proj e x ∂μ d
def bend (e : Space d) (t : ℝ) := ∫ x, -Real.cos (t * proj e x) * (proj e x)^2 ∂μ d

theorem wave_radial (t : ℝ) : Function.IsRadial (fun e : Space d => wave e t) := by
  apply (Function.isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro g
  funext e
  change wave (g e) t = wave e t
  unfold wave
  rw [rotate g]
  simp only [proj_rotate]

#print axioms cross_zero
#print axioms wave_radial
end Sharpness.Packing.Angular
