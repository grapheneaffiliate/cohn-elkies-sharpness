import InsideDefinition
import InsideBound

/-! Transport any finite model sample inside a recurrent separated configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d n : ℕ} {r R T b a ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem transfer_sample (hr : 0 < r) (hR : 0 < R) (hs : Separated r S)
    (hy : Separated r Y) (hg : SquaredGrid 2 Y)
    (hsub : (s : Set (Space d)) ⊆ Y ∩ ball 0 R)
    (hrep : ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, ∃ x ∈ S, D < ‖x‖ ∧ Hits R ε Y (viewed x S)) :
    Occurs S r (R+1) s.card := by
  intro ε hε D
  let δ := min (min 1 (r/2)) (ε/(8*(R+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ r/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δ ≤ ε/(8*(R+1)) := min_le_right _ _
  obtain ⟨x,hx,hfar,hnear⟩ := hrep δ hδ (D+(R+1))
  let q (i : Fin s.card) := (s.equivFin.symm i).val
  have hq (i : Fin s.card) : q i ∈ Y ∩ ball 0 R := hsub (s.equivFin.symm i).property
  have hball (i : Fin s.card) : ‖q i‖ < R := by
    simpa only [mem_ball,dist_zero_right] using (hq i).2
  choose p hp hdist using fun i => hnear (q i) (hq i).1 (hball i)
  have hbound (i : Fin s.card) : ‖p i‖ < R+1 := by
    have hi := dist_triangle (p i) (q i) 0
    rw [dist_zero_right,dist_zero_right,dist_comm] at hi
    linarith only [hi,hball i,hdist i,hδ₁]
  refine ⟨x,hx,by linarith,fun i => p i+x,?_,?_⟩
  · intro i
    have hm : dist (p i+x) x < R+1 := by
      rw [dist_eq_norm,add_sub_cancel_right]
      exact hbound i
    refine ⟨hp i,?_,hm⟩
    have hi := dist_triangle x (p i+x) 0
    rw [dist_zero_right,dist_zero_right,dist_comm] at hi
    linarith only [hfar,hi,hm]
  intro i j hne
  have hdiff : q i ≠ q j := fun e => hne (s.equivFin.symm.injective (Subtype.ext e))
  have hdist' := hy (hq i).1 (hq j).1 hdiff
  have hne' : p i+x ≠ p j+x := by
    intro h
    have hd := change_dist (hdist i) (hdist j)
    rw [add_right_cancel h,dist_self] at hd
    linarith [(abs_lt.mp hd).2]
  refine ⟨hs (hp i) (hp j) hne',?_⟩
  obtain ⟨m,hm⟩ := hg (hq i).1 (hq j).1 hdiff
  refine ⟨m,?_⟩
  rw [dist_add_right,← hm]
  exact change_square (by positivity : 0 < R+1)
    ((hball i).trans (by linarith)) (hbound i) ((hball j).trans (by linarith)) (hbound j)
    (hdist i) (hdist j) hδ₃

#print axioms transfer_sample

end Sharpness.Packing.Stability
