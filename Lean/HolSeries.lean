import HolTerm

/-! Holomorphic sums with local uniform majorants up to the boundary. -/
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

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

variable {e : Space d} {t s₁ : ℝ} {φ : 𝓢(Space d,ℂ)}

structure OnStrip (b : ℝ) (H : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ H (strip b)
  cont : ContinuousOn H (band b)

theorem OnStrip.add {F G : ℂ → ℂ} (h : OnStrip b F) (g : OnStrip b G) :
    OnStrip b (fun z => F z+G z) := ⟨h.diff.add g.diff,h.cont.add g.cont⟩

theorem OnStrip.sub {F G : ℂ → ℂ} (h : OnStrip b F) (g : OnStrip b G) :
    OnStrip b (fun z => F z-G z) := ⟨h.diff.sub g.diff,h.cont.sub g.cont⟩

theorem weighted_series (hr : 0 < r) (hs : Separated r X)
    (F : Space d → ℂ → ℂ) (hd : ∀ x ∈ X, Differentiable ℂ (F x))
    (h : ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ X, ∀ z ∈ band b, ‖z‖ ≤ L → ‖F x z‖ ≤ C*wt x) :
    OnStrip b (fun z => ∑' x : X, F x z) := by
  have hu := summable_wt hr hs
  constructor
  · intro z hz
    obtain ⟨C,_,hc⟩ := h (‖z‖+1) (by positivity)
    let V := strip b ∩ ball (0:ℂ) (‖z‖+1)
    have ho : IsOpen V := (strip_open _).inter isOpen_ball
    have hm : z ∈ V := ⟨hz,by rw [mem_ball,dist_zero_right];linarith⟩
    have hi := Complex.differentiableOn_tsum_of_summable_norm (F:=fun x : X => F x)
      (hu.mul_left C) (fun x => (hd x x.property).differentiableOn) ho
      (fun x w hw => hc x x.property w (in_band _ hw.1)
        (by simpa using (mem_ball.mp hw.2).le))
    exact (hi.differentiableAt (ho.mem_nhds hm)).differentiableWithinAt
  · intro z hz
    obtain ⟨C,_,hc⟩ := h (‖z‖+1) (by positivity)
    let V := band b ∩ ball (0:ℂ) (‖z‖+1)
    have hm : z ∈ ball (0:ℂ) (‖z‖+1) := by rw [mem_ball,dist_zero_right];linarith
    have hi := continuousOn_tsum (s:=V) (f:=fun x : X => F x)
      (fun x => (hd x x.property).continuous.continuousOn) (hu.mul_left C)
      (fun x w hw => hc x x.property w hw.1 (by simpa using (mem_ball.mp hw.2).le))
    exact (hi z ⟨hz,hm⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hm)))

def signal (φ : 𝓢(Space d,ℂ)) (e : Space d) (X : Set (Space d)) (z : ℂ) :=
  ∑' x : X, term φ e x z

theorem on_upper (hr : 0 < r) (hs : Separated r X) (φ : 𝓢(Space d,ℂ))
    (hm : 0 ≤ M) (h : ∀ x ∈ X, -M ≤ ⟪e,x⟫) (b : ℝ) : OnStrip b (signal φ e X) := by
  refine weighted_series hr hs (term φ e) (fun _ _ => term_diff _ _ _) ?_
  obtain ⟨C,hC,hb⟩ := rapid_wt φ
  refine fun _ _ => ⟨C*growth b M,mul_pos hC (growth_pos _ _),fun x hx z hz _ => ?_⟩
  rw [term,norm_mul,mul_right_comm C]
  exact mul_le_mul (hb x) (wave_le hz hm (h x hx)) (norm_nonneg _)
    (mul_nonneg hC.le (wt_pos _).le)

#print axioms on_upper
end Boundary
end Sharpness.Packing.Horizon
