import OrbGrow

/-! Coding rooted views by subsets of a single finite net. -/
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

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

theorem bounded_reps {α β : Type} [Finite β] (g : α → β) (h : α → ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : α, ∃ y : α, h y ≤ D ∧ g x = g y := by
  have h' (t : Set.range g) : ∃ y, g y = t.val := t.property
  choose u hu using h'
  obtain ⟨D,hd⟩ := (Set.finite_range (fun t => h (u t))).bddAbove
  refine ⟨max 1 D,lt_of_lt_of_le one_pos (le_max_left _ _),fun x => ?_⟩
  let t : Set.range g := ⟨g x,x,rfl⟩
  exact ⟨u t,(hd (Set.mem_range_self t)).trans (le_max_right _ _),(hu t).symm⟩

def code (t : Set (Space d)) (q : ℝ) (X : Set (Space d)) : Set t :=
  {a | ∃ x ∈ X, dist x (a : Space d) < q/2}

theorem code_along {t : Set (Space d)}
    (hc : closedBall (0:Space d) L ⊆ ⋃ x ∈ t, ball x (q/2))
    (h : code t q X = code t q Y) : along X Y L q := by
  intro x hx hn
  obtain ⟨a,ha,hd⟩ := Set.mem_iUnion₂.mp (hc (mem_closedBall.mpr
    (by rw [dist_zero_right];exact hn.le : dist x 0 ≤ L)))
  have he : (⟨a,ha⟩ : t) ∈ code t q Y := h ▸ (show (⟨a,ha⟩ : t) ∈ code t q X from
    ⟨x,hx,mem_ball.mp hd⟩)
  obtain ⟨y,hy,hy'⟩ := he
  change dist y a < q/2 at hy'
  exact ⟨y,hy,by linarith only [mem_ball.mp hd,hy',dist_triangle x a y,dist_comm a y]⟩

def FewRoots (X : Set (Space d)) :=
  ∃ D : ℝ, 0 < D ∧ ∀ x ∈ X, ∃ y ∈ X, ‖y‖ ≤ D ∧ Congruent (recenter X x) (recenter X y)

theorem Witness.few (h : Witness P f X) : FewRoots X := by
  classical
  obtain ⟨L,q,_,hq,he⟩ := determining_ball P h.high
  obtain ⟨t,_,ht,hc⟩ := (isCompact_closedBall (0:Space d) L).finite_cover_balls (half_pos hq.pos)
  let _ := ht.fintype
  obtain ⟨D,hd,hu⟩ := bounded_reps (fun x : X => code t q (recenter X x)) (fun x => ‖x.val‖)
  refine ⟨D,hd,fun x hx => ?_⟩
  obtain ⟨y,hy,heq⟩ := hu ⟨x,hx⟩
  refine ⟨y,y.property,hy,he _ _ (h.centered _) (h.centered _) (move_root _ hx)
    (move_root _ y.property) ⟨ident d,?_⟩⟩
  have hi (Z : Set (Space d)) : orient (ident d) Z = Z := Set.image_id _
  rw [hi]
  exact ⟨code_along hc heq,code_along hc heq.symm⟩

#print axioms Witness.few
end Sharpness.Packing.Horizon
