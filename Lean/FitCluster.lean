import FitPairs

/-! Limiting positions and displacements in the interior of growing patches. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace RigidPair
open Tangent
variable {Y : State d P} {v u : Space d} {a b t ε : ℝ}

abbrev large := (U : Filter ℕ)
variable {X : ℕ → State d P} {α : ℕ → ℝ} {w₁ w₂ : Space d}

def location (Y : State d P) (x : Space d) := scale Y Y.p x

def Realized (X : ℕ → State d P) (u w : Space d) : Prop :=
  ∃ x : ℕ → Space d, (∀ᶠ n in large, x n ∈ coreSet (X n)) ∧
    Tendsto (fun n => location (X n) (x n)) large (𝓝 u) ∧
    Tendsto (fun n => (X n).w (x n)) large (𝓝 w)

theorem compact_limit {f : ℕ → Space d} {a : ℝ}
    (hf : ∀ᶠ n in large, ‖f n‖ ≤ a) : ∃ w, Tendsto f large (𝓝 w) := by
  have hb : closedBall (0 : Space d) a ∈ U.map f := by
    change ∀ᶠ n in large, f n ∈ closedBall 0 a
    simpa only [mem_closedBall,dist_zero_right] using hf
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hb
  exact ⟨w,hw⟩

theorem in_core {Y : State d P} (hx : x ∈ Y.s) :
    x ∈ coreSet Y ↔ ‖location Y x‖ < 1/32 := by
  rw [coreSet,in_window,and_iff_right hx,location,scale_norm,div_lt_iff₀ Y.pos,
    show 1/32 * Y.R = Y.R/32 by ring]

theorem cluster {x : ℕ → Space d} (hx : ∀ᶠ n in large, x n ∈ coreSet (X n)) :
    ∃ u w, Realized X u w ∧ Tendsto (fun n => location (X n) (x n)) large (𝓝 u) ∧
      Tendsto (fun n => (X n).w (x n)) large (𝓝 w) := by
  obtain ⟨u,hu⟩ := compact_limit (f:=fun n => location (X n) (x n)) (a:=1/32)
    (hx.mono fun n h => ((in_core (in_window.mp h).1).mp h).le)
  obtain ⟨w,hw⟩ := compact_limit (f:=fun n => (X n).w (x n)) (a:=1)
    (hx.mono fun n h => (X n).bound _ (near_large _ (near_core _ h)))
  exact ⟨u,w,⟨x,hx,hu,hw⟩,hu,hw⟩

theorem realize (hr : Tendsto (fun n => (X n).R) atTop atTop)
    (hu : ‖u‖ < 1/32) : ∃ w, Realized X u w := by
  have h₁ (n : ℕ) : (X n).realPoint u ∈ ball (X n).p (6*(X n).R) := by
    rw [mem_ball,State.point_rad,mul_comm]
    exact mul_lt_mul_of_pos_right (by linarith) (X n).pos
  choose x hx he using fun n => (X n).good.cover _ (h₁ n)
  have h₀ : Tendsto (fun n => P.r / (X n).R) large (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hr.mono_left fine)
  have ht : Tendsto (fun n => location (X n) (x n)) large (𝓝 u) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h₀.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_comm,location]
    have h := he n
    rw [normalized_dist,mul_comm] at h
    exact ((lt_div_iff₀ (X n).pos).mpr h).trans hn
  have h' : ∀ᶠ n in large, x n ∈ coreSet (X n) :=
    (ht.norm.eventually (gt_mem_nhds hu)).mono (fun n h => (in_core (hx n)).mpr h)
  obtain ⟨v,w,hv,hv',_⟩ := cluster h'
  exact ⟨w,(tendsto_nhds_unique ht hv').symm ▸ hv⟩

#print axioms realize
end RigidPair
end Sharpness.Packing.Rigid
