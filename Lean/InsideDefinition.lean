import InsideBudget

/-! Large approximate even patches made of actual points of a prescribed set. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d n : ℕ} {r R T b a ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

def Occurs (S : Set (Space d)) (r R : ℝ) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, ∃ x ∈ S, D < ‖x‖ ∧ ∃ p : Fin n → Space d,
    (∀ i, p i ∈ S ∧ D < ‖p i‖ ∧ dist (p i) x < R) ∧
    ∀ i j, i ≠ j → r ≤ dist (p i) (p j) ∧
      ∃ m : ℕ, |dist (p i) (p j)^2 - 2*m| < ε

def Inside (r : ℝ) (S : Set (Space d)) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∀ a : ℝ, 0 < a → ∀ T : ℝ,
    ∃ R : ℝ, T < R ∧ 0 < R ∧ ∃ n : ℕ, b * vol d (R+a) < n ∧ Occurs S r R n

theorem Occurs.patch (h : Occurs S r R n) : ApproxPatch d n r R := by
  intro ε hε
  obtain ⟨x,_,_,p,hp,he⟩ := h ε hε 0
  refine ⟨fun i => p i-x,?_,?_⟩
  · intro i
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact (hp i).2.2.le
  intro i j hne
  rw [dist_sub_right]
  obtain ⟨hsep,m,hm⟩ := he i j hne
  exact ⟨hsep.trans (le_add_of_nonneg_right hε.le),m,hm.le⟩

theorem Inside.patches (hr : 0 < r) (h : Inside r S) : Patches d r := by
  intro T
  obtain ⟨R,hR,_,n,hn,hs⟩ := h (1 / Real.sqrt 2) (by positivity) grid_threshold.2
    (r+r+2*(d:ℝ)*r) (by positivity) T
  rw [show R+(r+r+2*(d:ℝ)*r) = R+r+r+2*(d:ℝ)*r by ring] at hn
  exact ⟨R,hR,n,hn,hs.patch⟩

#print axioms Occurs.patch
#print axioms Inside.patches

end Sharpness.Packing.Stability
