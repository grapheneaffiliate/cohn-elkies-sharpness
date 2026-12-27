import HolUnique

/-! Matching and congruence of rooted infinite configurations. -/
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

def along (X Y : Set (Space d)) (R q : ℝ) :=
  ∀ x ∈ X, ‖x‖ < R → ∃ y ∈ Y, dist x y ≤ q

def Near (X Y : Set (Space d)) (R q : ℝ) := along X Y R q ∧ along Y X R q

def orient (O : Orth d) (X : Set (Space d)) := O '' X
def recenter (X : Set (Space d)) (c : Space d) := move (ident d) c X

def Congruent (X Y : Set (Space d)) := ∃ O : Orth d, orient O X = Y

def MatchedAt (X Y : Set (Space d)) (R q : ℝ) :=
  ∃ O : Orth d, Near (orient O X) Y R q

theorem orient_eq (O : Orth d) (X : Set (Space d)) : orient O X = move O 0 X := by
  have he : shift O 0 = ⇑O := funext fun x => by simp [shift]
  rw [move,he];rfl

theorem orient_trans (O U : Orth d) (X : Set (Space d)) :
    orient U (orient O X) = orient (O.trans U) X := by
  rw [orient,orient,Set.image_image]
  rfl

theorem orient_zero (O : Orth d) (h : 0 ∈ X) : 0 ∈ orient O X :=
  ⟨0,h,map_zero O⟩

theorem rec_mem : x ∈ recenter X c ↔ x+c ∈ X := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change y-c+c ∈ X
    rwa [sub_add_cancel]
  exact fun h => ⟨_,h,by change x+c-c=x;rw [add_sub_cancel_right]⟩

theorem rec_sub (hx : x ∈ X) (c : Space d) : x-c ∈ recenter X c :=
  ⟨x,hx,rfl⟩

theorem Witness.oriented (h : Witness P f X) (O : Orth d) : Witness P f (orient O X) := by
  rw [orient_eq]
  exact h.frame _ _

theorem Witness.centered (h : Witness P f X) (c : Space d) : Witness P f (recenter X c) :=
  h.frame _ _

structure Contains (X : Set (Space d)) (s : Finset (Space d)) (L : ℝ) : Prop where
  sub : (s:Set (Space d)) ⊆ X
  all : ∀ x ∈ X, ‖x‖ < L → x ∈ s

theorem Contains.orient_set (h : Contains X s L) (O : Orth d) :
    Contains (orient O X) (rot O s) L := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_rot.mp hx
    exact ⟨y,h.sub hy,rfl⟩
  rintro _ ⟨x,hx,rfl⟩ hd
  rw [O.norm_map] at hd
  exact mem_rot.mpr ⟨x,h.all _ hx hd,rfl⟩

theorem Witness.finite (h : Witness P f X) (hr : 0 < R) (hq : 0 < q) :
    ∃ s : Finset (Space d), Contains X s (R+q) ∧ Good P s 0 R := by
  obtain ⟨L,hL,hg⟩ := h.views
  refine ⟨view X 0 (R+q+L),⟨fun _ hx => ((mem_view P.hr h.sep).mp hx).1,
    fun _ hx he => (mem_view P.hr h.sep).mpr ⟨hx,?_⟩⟩,?_⟩
  · rw [dist_zero_right]
    linarith
  exact (hg _ (by positivity)).mono (by rw [dist_self];linarith)

#print axioms Witness.finite
end Sharpness.Packing.Horizon
