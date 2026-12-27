import FitSkew

/-! Uniform approximation of the normalized displacement by an infinitesimal isometry. -/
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

variable {X : ℕ → State d P} {α : ℕ → ℝ} {w₁ w₂ : Space d}

theorem select {F : ℕ → Space d → Prop} (h : ∀ᶠ n in large, ∃ x, F n x) :
    ∃ x : ℕ → Space d, ∀ᶠ n in large, F n (x n) :=
  ⟨fun n => Classical.epsilon (F n),h.mono fun _ hh => Classical.epsilon_spec hh⟩

theorem common_motion (hr : Tendsto (fun n => (X n).R) atTop atTop)
    (he : ∀ n, Exact (X n) (α n)) :
    ∃ (b : Space d) (K : Op d), Skew K ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in large, ∀ x ∈ coreSet (X n),
        ‖(X n).w x - (b + K (location (X n) x))‖ < ε := by
  obtain ⟨b,K,hk,h⟩ := rigid_relation hr (related hr he)
  refine ⟨b,K,hk,?_⟩
  intro ε hε
  by_contra hn
  have hbad : ∀ᶠ n in large, ∃ x ∈ coreSet (X n),
      ε ≤ ‖(X n).w x - (b + K (location (X n) x))‖ := by
    have hh := not_eventually.mp hn
    apply (Ultrafilter.frequently_iff_eventually (f:=U)).mp
    exact hh.mono fun n h' => by simpa using h'
  obtain ⟨x,hx⟩ := select hbad
  obtain ⟨u,w,hu,hu',hw⟩ := cluster (X:=X) (x:=x) (hx.mono fun _ h' => h'.1)
  have ht := (hw.sub (((K.continuous.tendsto u).comp hu').const_add b)).norm
  rw [← h _ _ hu,sub_self,norm_zero] at ht
  obtain ⟨n,ha,hb⟩ := (hx.and (ht.eventually (gt_mem_nhds hε))).exists
  exact ha.2.not_gt hb

#print axioms common_motion
end RigidPair
end Sharpness.Packing.Rigid
