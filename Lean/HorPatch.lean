import HorSolid

/-! Recover finite contact patches and good sets without any lower density assumption on a view. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

theorem Solid.patch (hr : 0 < r) (hf : IntegrableOptimizer r f) (hR : 0 < R)
    (h : Solid r f X (ball 0 (R-r))) : ContactPatch r R (-1) f (view X 0 R) := by
  have sub {x} (hx : x ∈ view X 0 R) := ((mem_view hr h.sep).mp hx).1
  have hs := view_sep hr h.sep 0 R
  have hl (z : Space d) (hz : z ∈ ball (0 : Space d) (R-r)) :
      1 ≤ ∑ x ∈ view X 0 R, (f (z-x)).re := by
    apply h.lower z hz _ (fun _ hx => sub hx)
    intro x hx hd
    exact (mem_view hr h.sep).mpr ⟨hx,by linarith [mem_ball.mp hz,dist_triangle x z 0]⟩
  have hv : 0 < vol d R :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) hR).ne' measure_ball_lt_top.ne
  refine ⟨fun x hx => mem_closedBall.mpr ((mem_view hr h.sep).mp hx).2,
    by linarith [Nat.cast_nonneg (α:=ℝ) (view X 0 R).card],
    hs,fun x hx y hy => h.persist x (sub hx) y (sub hy),?_,hl,?_,?_⟩
  · intro x hx y hy hn
    exact hf.zeros _ (by rw [← dist_eq_norm];exact hs hx hy hn)
      (h.persist x (sub hx) y (sub hy) hn)
  · intro z hz
    by_contra! he
    have ha : (∑ x ∈ view X 0 R, (f (z-x)).re) ≤ 0 :=
      sum_nonpos fun x hx => hf.tail _ (by rw [← dist_eq_norm];exact he x hx)
    exact one_pos.not_ge ((hl z hz).trans ha)
  · intro x hx hi v hv
    exact inward_contact hr hf (fun _ hw => hf.strict_peak hr hw) hs hl hx hi hv

theorem Solid.global_move (hf : Function.IsRadial f) (h : Solid r f X Set.univ)
    (O : Orth d) (c : Space d) : Solid r f (move O c X) Set.univ := by
  have hb (R : ℝ) := Solid.move_ball hf (h.mono (Set.subset_univ (ball c R))) O
  exact ⟨(hb 0).sep,(hb 0).persist,fun z _ => (hb (dist z 0+1)).lower z
    (mem_ball.mpr (by linarith))⟩

theorem Solid.cover (hr : 0 < r) (hf : IntegrableOptimizer r f) (h : Solid r f X Set.univ)
    (z : Space d) : ∃ x ∈ X, dist z x < r := by
  by_contra! he
  have hi := h.lower z (Set.mem_univ _) (view X z r) (fun _ hx => ((mem_view hr h.sep).mp hx).1)
    (fun _ hx hd => (mem_view hr h.sep).mpr ⟨hx,hd⟩)
  refine one_pos.not_ge (hi.trans (sum_nonpos fun x hx => hf.tail _ ?_))
  rw [← dist_eq_norm]
  exact he x ((mem_view hr h.sep).mp hx).1

#print axioms Solid.patch
#print axioms Solid.cover
end Sharpness.Packing.Horizon
