import FitTilt
import FitSize

/-! Contact balance bounds the whole set of slopes supported at one vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Support
variable {u : Space d → ℝ} {a M A : ℝ} {v w : Space d}

theorem score_sum (g : Good P s p R) (h : Harmonic P.r s u p R)
    (hx : x ∈ window s p R) (A : ℝ) (v : Space d) :
    ∑ y ∈ contacts P.r s x, (score p R A u v x - score p R A u v y) =
      (contacts P.r s x).card * (A * P.r^2) := by
  have he (y : Space d) (hy : y ∈ contacts P.r s x) :
      score p R A u v x - score p R A u v y =
      R^2 * (u x-u y) - (2*A) * ⟪x-p,x-y⟫ + ⟪v,x-y⟫ + A*P.r^2 := by
    have h1 := norm_sub_sq_real (x-p) (x-y)
    have h2 : ‖x-y‖ = P.r := by rw [← dist_eq_norm,(mem_contacts.mp hy).2]
    rw [show x-p-(x-y) = y-p by abel,h2] at h1
    unfold score
    rw [h1];simp only [inner_sub_right]
    ring
  have hb : ∑ y ∈ contacts P.r s x, (x-y) = 0 := g.balance _ hx
  have hh : ∑ y ∈ contacts P.r s x, (u x-u y) = 0 := h _ hx
  rw [sum_congr rfl he,sum_add_distrib,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,← mul_sum,hh,← _root_.inner_sum,← _root_.inner_sum,hb]
  simp

theorem neighbor_window (hR : 2*P.r ≤ R) (hx : x ∈ window s p (R/2))
    (hy : y ∈ contacts P.r s x) : y ∈ window s p R := by
  obtain ⟨hy,he⟩ := mem_contacts.mp hy
  exact in_window.mpr ⟨hy,by
    linarith only [hR,(in_window.mp hx).2,he,dist_comm y x,dist_triangle y x p]⟩

theorem score_bound (g : Good P s p R) (h : Harmonic P.r s u p R)
    (hR : 2*P.r ≤ R) (hx : x ∈ window s p (R/2)) (hA : 0 < A)
    (hv : Supports s p R A u x v) (hw : Supports s p R A u x w)
    (hy : y ∈ contacts P.r s x) :
    ⟪v-w,y-x⟫ ≤ 3^d * (A * P.r^2) := by
  have hr := P.hr
  have hx' := window_mono (s:=s) (show dist p p + R/2 ≤ R by rw [dist_self];linarith) hx
  have hu := hv y (neighbor_window hR hx hy)
  have hb : score p R A u w x - score p R A u w y ≤ 3^d * (A * P.r^2) := by
    refine (single_le_sum (f:=fun z => score p R A u w x - score p R A u w z)
      (fun z hz => sub_nonneg.mpr (hw z (neighbor_window hR hx hz))) hy).trans ?_
    rw [score_sum g h hx']
    exact mul_le_mul_of_nonneg_right (degree_le g x) (by positivity)
  unfold score at hu hb
  simp only [inner_sub_left,inner_sub_right] at hu hb ⊢
  linarith only [hu,hb]

#print axioms score_bound
end Support
end Sharpness.Packing.Rigid
