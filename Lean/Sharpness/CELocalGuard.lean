import Sharpness.CEQuiet

/-! A uniform guard on truncating the potential of a separated finite set. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric
open scoped SchwartzMap
namespace Sharpness.Packing
open HalfMass

theorem local_guard {d : ℕ} {r L δ : ℝ} (hr : 0 < r) (hL : r ≤ L) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (f : Space d → ℂ) (g : 𝓢(Space d, ℂ)), Feasible g r →
      (∀ x, ‖x‖ ≤ L → dist (g x) (f x) ≤ η) →
      ∀ (s : Finset (Space d)), Separated r (s : Set (Space d)) → ∀ (z : Space d),
        (∑ x ∈ s, (g (z-x)).re) ≤
          (∑ x ∈ s, if ‖z-x‖ ≤ L then (f (z-x)).re else 0) + δ := by
  obtain ⟨K,hK,hcap⟩ := window_cap (d:=d) hr (L+1)
  let η := δ/K
  have hη : 0 < η := div_pos hδ hK
  refine ⟨η,hη,?_⟩
  intro f g hg happ s hs z
  let t := s.filter (fun x => ‖z-x‖ ≤ L)
  have ht : Separated r (t : Set (Space d)) :=
    fun _ hx _ hy => hs (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
  have hb (x) (hx : x ∈ t) : x ∈ ball z (L+1) := by
    rw [mem_ball,dist_comm,dist_eq_norm]
    exact ((Finset.mem_filter.mp hx).2).trans_lt (lt_add_one L)
  have hsum : (∑ x ∈ s, if ‖z-x‖ ≤ L then η else 0) ≤ δ := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hcap z t ht hb) hη.le).trans_eq
      (mul_div_cancel₀ δ hK.ne')
  refine le_trans ?_ (add_le_add le_rfl hsum)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : ‖z-x‖ ≤ L
  · rw [ite_eq_left hx,ite_eq_left hx]
    have hh := happ (z-x) hx
    rw [dist_eq_norm] at hh
    have hh' := (Complex.re_le_norm _).trans hh
    rw [Complex.sub_re] at hh'
    linarith only [hh']
  · rw [ite_eq_right hx,ite_eq_right hx,add_zero]
    exact hg.tail _ (hL.trans (le_of_not_ge hx))

#print axioms local_guard
end Sharpness.Packing
