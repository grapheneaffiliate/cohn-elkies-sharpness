import GeoPrice

/-! A cut separating one nearby noncontact per vertex must have many neighbors. -/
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

variable {u : Finset (Space d)} {H : Space d → ℝ} {C K : ℝ}

def edge (r C : ℝ) (x y : Space d) := if dist x y = r then C else 0

theorem row_mark (hC : 0 < C)
    (hp : ∀ v : Space d, ‖v‖ = r → H v ≤ C)
    (hn : ∀ v : Space d, r+δ ≤ ‖v‖ → H v ≤ 0)
    (hu : ∀ v : Space d, r+δ ≤ ‖v‖ → ‖v‖ ≤ B → H v ≤ -1)
    (hg : Gap r δ s) (ht : t ⊆ s) (hx : x ∈ t)
    (hw : ∃ y ∈ s \ t, r+δ ≤ dist x y ∧ dist x y ≤ B) :
    (∑ y ∈ s \ t, H (x-y)) + 1 ≤ ∑ y ∈ s \ t, edge r C x y := by
  classical
  obtain ⟨y,hy,hl,hh⟩ := hw
  rw [dist_eq_norm] at hl hh
  have h1 := hu _ hl hh
  have h2 : 0 ≤ edge r C x y := by unfold edge;split <;> linarith
  rw [← sum_erase_add _ _ hy,← sum_erase_add _ (edge r C x) hy,add_assoc]
  refine add_le_add (sum_le_sum ?_) (by linarith)
  intro z hz
  obtain ⟨hz',hnz⟩ := mem_sdiff.mp (mem_of_mem_erase hz)
  have h := hg _ (ht hx) _ hz' (fun eq => hnz (eq ▸ hx))
  unfold edge
  split
  · rename_i he
    rw [dist_eq_norm] at he
    exact hp _ he
  · rename_i he
    have hw := h.resolve_left he
    rw [dist_eq_norm] at hw
    exact hn _ hw

theorem col_mark (hr : 0 < r) (hC : 0 < C)
    (hc : ∀ z : Space d, ∀ p : Finset (Space d),
      Separated r (p : Set (Space d)) → (∀ y ∈ p, y ∈ ball z (2*r)) → (p.card : ℝ) ≤ K)
    (hs : Separated r (s : Set (Space d))) (ht : t ⊆ s) (hu : u ⊆ s)
    (he : ∀ x ∈ t, ∀ y ∈ s, dist x y = r → y ∈ u) :
    ∑ y ∈ s \ t, ∑ x ∈ t, edge r C x y ≤ ((u \ t).card : ℝ) * (K*C) := by
  classical
  let U := u \ t
  have hs' : U ⊆ s \ t := sdiff_subset_sdiff hu le_rfl
  calc
    _ ≤ ∑ y ∈ U, ∑ x ∈ t, edge r C x y := by
      refine sum_le_sum_of_subset_of_nonpos hs' ?_
      intro y hy hn
      obtain ⟨hys,hyt⟩ := mem_sdiff.mp hy
      refine sum_nonpos fun x hx => ?_
      have hh : dist x y ≠ r := fun h => hn (mem_sdiff.mpr ⟨he x hx y hys h,hyt⟩)
      exact (ite_eq_right hh : edge r C x y = 0).le
    _ ≤ ∑ _y ∈ U, K*C := by
      refine sum_le_sum fun y _ => ?_
      let p := t.filter fun x => dist x y = r
      have hpt : p ⊆ t := filter_subset _ _
      have hi := hc y p (fun _ hx _ hy hn => hs (ht (hpt hx)) (ht (hpt hy)) hn) (by
        intro x hx
        rw [mem_ball,(mem_filter.mp hx).2]
        linarith)
      unfold edge
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hi hC.le
    _ = _ := by rw [sum_const,nsmul_eq_mul]

#print axioms row_mark
#print axioms col_mark
end Boundary
end Sharpness.Packing
