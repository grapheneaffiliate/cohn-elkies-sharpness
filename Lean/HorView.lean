import FitAlign

/-! Finite views of separated configurations at arbitrary centers and in arbitrary frames. -/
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

def view (X : Set (Space d)) (c : Space d) (R : ℝ) : Finset (Space d) := by
  classical
  exact if h : (X ∩ closedBall c R).Finite then h.toFinset else ∅

theorem finite_view (hr : 0 < r) (hs : Separated r X) (c : Space d) (R : ℝ) :
    (X ∩ closedBall c R).Finite := by
  by_contra hn
  obtain ⟨K,_,h⟩ := window_cap (d:=d) hr (R+1)
  obtain ⟨n,hn'⟩ := exists_nat_gt K
  obtain ⟨s,hs',he⟩ := Set.Infinite.exists_subset_card_eq hn n
  have hb := h c s (fun _ hx _ hy => hs (hs' hx).1 (hs' hy).1)
    (fun _ hx => mem_ball.mpr (lt_add_of_le_of_pos (mem_closedBall.mp (hs' hx).2) one_pos))
  rw [he] at hb
  exact hn'.not_ge hb

theorem mem_view (hr : 0 < r) (hs : Separated r X) :
    x ∈ view X c R ↔ x ∈ X ∧ dist x c ≤ R := by
  rw [view,dite_eq_left (finite_view hr hs c R),Set.Finite.mem_toFinset,Set.mem_inter_iff,mem_closedBall]

theorem view_sep (hr : 0 < r) (hs : Separated r X) (c : Space d) (R : ℝ) :
    Separated r (view X c R : Set (Space d)) :=
  fun _ hx _ hy => hs ((mem_view hr hs).mp hx).1 ((mem_view hr hs).mp hy).1

def shift (O : Orth d) (c x : Space d) := O (x-c)
def move (O : Orth d) (c : Space d) (X : Set (Space d)) := shift O c '' X

theorem shift_add (O : Orth d) (c x y : Space d) :
    shift O c x - shift O c y = O (x-y) := by
  rw [shift,shift,← map_sub,sub_sub_sub_cancel_right]

theorem shift_dist (O : Orth d) (c x y : Space d) :
    dist (shift O c x) (shift O c y) = dist x y := by
  rw [dist_eq_norm,shift_add,O.norm_map,← dist_eq_norm]

theorem shift_norm (O : Orth d) (c x : Space d) :
    dist (shift O c x) 0 = dist x c := by
  rw [dist_zero_right,shift,O.norm_map,dist_eq_norm]

theorem shift_inj (O : Orth d) (c : Space d) : Function.Injective (shift O c) :=
  fun x y e => dist_eq_zero.mp (by rw [← shift_dist O c x y,e,dist_self])

theorem shift_onto (O : Orth d) (c : Space d) : Function.Surjective (shift O c) :=
  fun x => ⟨O.symm x + c,by rw [shift,add_sub_cancel_right,O.apply_symm_apply]⟩

theorem move_sep (hs : Separated r X) (O : Orth d) (c : Space d) :
    Separated r (move O c X) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
  rw [shift_dist]
  exact hs hx hy (fun h => hn (congrArg _ h))

theorem move_root (O : Orth d) (hc : c ∈ X) : 0 ∈ move O c X :=
  ⟨c,hc,by simp [shift]⟩

theorem shift_persist (hx : Persistent r x) (O : Orth d) : Persistent r (O x) := by
  intro U hu hU he
  apply hx (O ⁻¹' U) (hu.preimage O.continuous) hU
  obtain ⟨b,hb,h⟩ := he
  refine ⟨b,hb,?_⟩
  intro ε hε
  obtain ⟨g,hg,hn,hc,hh⟩ := h ε hε
  refine ⟨g,hg,hn,hc,fun y hy h' => ?_⟩
  rw [hg.radial (O.norm_map y).symm]
  exact hh (O y) hy (by rwa [O.norm_map])

#print axioms move_sep
#print axioms shift_persist
end Sharpness.Packing.Horizon
