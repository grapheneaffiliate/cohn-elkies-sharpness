import GeoPair

/-! The signed interaction across any cut is nonnegative after a small displacement. -/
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

def cut (H : Space d → ℝ) (s t : Finset (Space d)) :=
  ∑ x ∈ t, ∑ y ∈ s \ t, H (x-y)

theorem same (p : ContactPatch r R a f s) (ht : t ⊆ s) :
    ∑ x ∈ t, ∑ y ∈ t, (f (x-y)).re = t.card * (f 0).re := by
  classical
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single_of_mem x hx,sub_self]
  intro y hy hn
  rw [p.zeros _ (ht hx) _ (ht hy) hn.symm,Complex.zero_re]

theorem shift_cut (hf : IntegrableOptimizer r f) (p : ContactPatch r R a f s)
    (ht : t ⊆ s) (v : Space d) (hi : ∀ x ∈ t, x+v ∈ ball (0 : Space d) (R-r)) :
    0 ≤ cut (fun u => (f (u+v)).re) s t := by
  classical
  have hh := shift_le hf t v
  rw [same p ht,hf.origin,Complex.one_re,mul_one] at hh
  have h : ∑ _x ∈ t, (1:ℝ) ≤ ∑ x ∈ t, ∑ y ∈ s, (f (x+v-y)).re :=
    sum_le_sum (fun x hx => p.lower _ (hi x hx))
  have h₂ :
      ∑ x ∈ t, ∑ y ∈ s, (f (x+v-y)).re =
        cut (fun u => (f (u+v)).re) s t + ∑ x ∈ t, ∑ y ∈ t, (f (x+v-y)).re := by
    rw [cut,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [sub_add_eq_add_sub _ _ v]
    exact (sum_sdiff ht).symm
  rw [h₂,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  linarith

def Good (r : ℝ) (f : Space d → ℂ) (H : Space d → ℝ) : Prop :=
  Continuous H ∧ ∃ L : ℝ, 0 < L ∧
    ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s →
    ∀ t ⊆ s, (∀ x ∈ t, x ∈ ball 0 (R-L)) → 0 ≤ cut H s t

theorem shifted (hr : 0 < r) (hf : IntegrableOptimizer r f) (v : Space d) :
    Good r f (fun u => (f (u+v)).re) := by
  refine ⟨hf.cont.re.comp (continuous_id.add continuous_const),r+‖v‖,by positivity,?_⟩
  intro R a s p t ht h
  refine shift_cut hf p ht v ?_
  intro x hx
  have hv := h x hx
  rw [mem_ball,dist_zero_right] at hv ⊢
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

#print axioms shift_cut
#print axioms shifted
end Boundary
end Sharpness.Packing
