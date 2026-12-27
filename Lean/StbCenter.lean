import StbOrth
import StbDensity

/-! Centering the local estimates at lattice points, and controlling perturbations of the orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem centered_fit (hx : x ∈ S) (hT : 0 < T) (he : 0 < ε)
    (hf : Fits r (T+ε) (ε/2) (viewed x S)) :
    ∃ e : Orth d, Close T ε (copy r e) (viewed x S) := by
  obtain ⟨_,Y,hY,hc⟩ := hf
  obtain ⟨y,hy,hy'⟩ := hc.2 0 (by simpa [mem_viewed] using hx) (by simpa using add_pos hT he)
  obtain ⟨e,h⟩ := centered_model hY hy
  have hn := viewed_close Y (T+ε) (show dist y 0 < ε/2 by rwa [dist_comm])
  rw [viewed_zero,h] at hn
  exact ⟨e,compose_close he hn hc⟩

theorem orient_hits {e g : Orth d} (hT : 0 < T)
    (h : dist (op e) (op g) < ε/T) : Hits T ε (copy r e) (copy r g) := by
  rintro _ ⟨x,hx,rfl⟩ hb
  refine ⟨(r/radius d) • g x,⟨x,hx,rfl⟩,?_⟩
  rw [dist_eq_norm] at h
  exact (op_control e g x (r/radius d)).trans_lt
    ((mul_le_mul_of_nonneg_left hb.le (norm_nonneg _)).trans_lt ((lt_div_iff₀ hT).mp h))

theorem orient_close {e g : Orth d} (hT : 0 < T)
    (h : dist (op e) (op g) < ε/T) : Close T ε (copy r e) (copy r g) :=
  ⟨orient_hits hT h,orient_hits hT (by rwa [dist_comm])⟩

theorem centered_sequence (hd : 3 ≤ d) (hr : 0 < r)
    (hs : Separated r S) (hu : upper S = ENNReal.ofReal (LP d r)) (i : ℕ) :
    ∃ (x : Space d) (e : Orth d), x ∈ S ∧ i < ‖x‖ ∧
      Close ((i:ℝ)+1) (1/((i:ℝ)+1)) (copy r e) (viewed x S) := by
  have hε : 0 < 1/((i:ℝ)+1) := by positivity
  obtain ⟨x,hx,hx',hf⟩ := arbitrarily_far hd hr hs hu
    (show 0 < ((i:ℝ)+1) + 1/((i:ℝ)+1) by positivity) (half_pos hε) i
  obtain ⟨e,he⟩ := centered_fit hx (by positivity) hε hf
  exact ⟨x,e,hx,hx',he⟩

#print axioms centered_fit
#print axioms orient_hits
#print axioms orient_close
#print axioms centered_sequence
end Sharpness.Packing.Stability
