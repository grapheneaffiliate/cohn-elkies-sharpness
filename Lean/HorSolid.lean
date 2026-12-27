import HorView

/-! Local potential conditions stable under changes of frame and local limits. -/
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

def StrongAt (r : ℝ) (f : Space d → ℂ) (X : Set (Space d)) (z : Space d) :=
  ∀ s : Finset (Space d), (s:Set (Space d)) ⊆ X →
    (∀ x ∈ X, dist x z ≤ r → x ∈ s) → 1 ≤ ∑ x ∈ s, (f (z-x)).re

structure Solid (r : ℝ) (f : Space d → ℂ) (X B : Set (Space d)) : Prop where
  sep : Separated r X
  persist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Persistent r (x-y)
  lower : ∀ z ∈ B, StrongAt r f X z

theorem solid_patch (hf : IntegrableOptimizer r f) (h : ContactPatch r R a f s) :
    Solid r f (s:Set (Space d)) (ball 0 (R-r)) := by
  refine ⟨h.sep,h.persist,fun z hz t ht hh => ?_⟩
  refine (h.lower z hz).trans (sum_le_sum_of_subset_of_nonpos ht ?_)
  intro x hx hn
  apply hf.tail
  rw [← dist_eq_norm,dist_comm]
  exact le_of_not_ge (fun he => hn (hh _ hx he))

theorem move_strong (hf : Function.IsRadial f) (O : Orth d) (c : Space d)
    (h : StrongAt r f X z) : StrongAt r f (move O c X) (shift O c z) := by
  intro s hs hh
  let t := s.preimage (shift O c) (shift_inj O c).injOn
  have ht : (t:Set _) ⊆ X := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hs (mem_preimage.mp hx)
    rwa [← shift_inj O c he]
  have ha : ∀ x ∈ X, dist x z ≤ r → x ∈ t := by
    intro x hx h'
    exact mem_preimage.mpr (hh _ ⟨x,hx,rfl⟩ (by rwa [shift_dist]))
  refine (h t ht ha).trans_eq ?_
  rw [← sum_preimage (shift O c) s (shift_inj O c).injOn _
    (fun x _ hn => (hn (shift_onto O c x)).elim)]
  exact sum_congr rfl (fun x _ => congrArg Complex.re (hf (by
    rw [shift_add]; exact (O.norm_map _).symm)))

theorem Solid.move_ball (hf : Function.IsRadial f) (h : Solid r f X (ball c R))
    (O : Orth d) : Solid r f (move O c X) (ball 0 R) := by
  refine ⟨move_sep h.sep _ _,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
    rw [shift_add]
    exact shift_persist (h.persist x hx y hy (fun h => hn (congrArg _ h))) O
  intro y hy
  obtain ⟨z,rfl⟩ := shift_onto O c y
  rw [mem_ball,shift_norm] at hy
  exact move_strong hf O c (h.lower z (mem_ball.mpr hy))

theorem Solid.mono (h : Solid r f X Y) (hs : Z ⊆ Y) : Solid r f X Z :=
  ⟨h.sep,h.persist,fun _ hz => h.lower _ (hs hz)⟩

#print axioms solid_patch
#print axioms Solid.move_ball
end Sharpness.Packing.Horizon
