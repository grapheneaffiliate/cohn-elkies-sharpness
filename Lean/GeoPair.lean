import GeoConsequence

/-! A displacement inequality for any finite subset of the centers. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Boundary
variable {δ B : ℝ} {t : Finset (Space d)}

theorem cosine_shift {ι : Type} (t : Finset ι) (u : ι → ℝ) (b : ℝ) :
    ∑ x ∈ t, ∑ y ∈ t, Real.cos ((u x+b)-u y) =
      Real.cos b * ((∑ x ∈ t, Real.cos (u x))^2 + (∑ x ∈ t, Real.sin (u x))^2) := by
  simp only [Real.cos_sub,Real.cos_add,Real.sin_add,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,← sum_mul]
  ring

theorem cosine_pd {ι : Type} (t : Finset ι) (u : ι → ℝ) (b : ℝ) :
    ∑ x ∈ t, ∑ y ∈ t, Real.cos ((u x+b)-u y) ≤
      ∑ x ∈ t, ∑ y ∈ t, Real.cos (u x-u y) := by
  have h := cosine_shift t u 0
  simp only [add_zero,Real.cos_zero,one_mul] at h
  rw [cosine_shift,h]
  exact mul_le_of_le_one_left (by positivity) (Real.cos_le_one _)

def atom (f : Space d → ℂ) (z w : Space d) := Real.cos (2*π*⟪w,z⟫) * (𝓕 f w).re

theorem int_atom (hf : IntegrableOptimizer r f) (z : Space d) : Integrable (atom f z) := by
  have h := hf.contHat
  refine hf.intHat.norm.mono' (by unfold atom;fun_prop) (.of_forall fun w => ?_)
  rw [atom,Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
    (Complex.abs_re_le_norm _)

theorem integral_atom (hf : IntegrableOptimizer r f) (z : Space d) :
    (∫ w, atom f z w) = (f z).re := by
  simpa only [hf.inversion,atom] using plain hf.contHat hf.intHat hf.realHat z

def expair (f : Space d → ℂ) (t : Finset (Space d)) (v w : Space d) :=
  ∑ x ∈ t, ∑ y ∈ t, atom f (x+v-y) w

theorem int_pair (hf : IntegrableOptimizer r f) (t : Finset (Space d)) (v : Space d) :
    Integrable (expair f t v) ∧
    (∫ w, expair f t v w) = ∑ x ∈ t, ∑ y ∈ t, (f (x+v-y)).re := by
  have hp (x : Space d) : Integrable (fun w => ∑ y ∈ t, atom f (x+v-y) w) :=
    integrable_finsetSum _ (fun _ _ => int_atom hf _)
  refine ⟨integrable_finsetSum _ (fun x _ => hp x),?_⟩
  unfold expair
  rw [integral_finsetSum _ (fun x _ => hp x)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun _ _ => int_atom hf _)]
  simp only [integral_atom hf]

theorem shift_le (hf : IntegrableOptimizer r f) (t : Finset (Space d)) (v : Space d) :
    ∑ x ∈ t, ∑ y ∈ t, (f (x+v-y)).re ≤ ∑ x ∈ t, ∑ y ∈ t, (f (x-y)).re := by
  have h (w : Space d) : expair f t v w ≤ expair f t 0 w := by
    simp only [expair,atom,add_zero,inner_sub_right,inner_add_right,mul_sub,mul_add,← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (cosine_pd t (fun x => 2*π*⟪w,x⟫) (2*π*⟪w,v⟫)) (hf.nonneg w)
  have hh := integral_mono (int_pair hf t v).1 (int_pair hf t 0).1 h
  rw [(int_pair hf t v).2,(int_pair hf t 0).2] at hh
  simpa only [add_zero] using hh

#print axioms cosine_pd
#print axioms shift_le
end Boundary
end Sharpness.Packing
