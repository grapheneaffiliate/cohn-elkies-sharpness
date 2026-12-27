import FitTrim

/-! An approximate match of two patches identifies their interior contact graphs. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

open RigidPair
variable {q ε : ℝ} {f : Space d → Space d}

variable {t : Finset (Space d)}

structure Small (P : Params) (q : ℝ) : Prop where
  pos : 0 < q
  tiny : q ≤ 1/10000000
  sep : 2*q < P.r
  gap : 2*q < P.δ

theorem has_small (P : Params) : ∃ q : ℝ, Small P q := by
  have ha := P.hr
  have hb := P.hδ
  refine ⟨min (min P.r P.δ / 4) (1/10000000),by
    constructor
    · positivity
    · apply min_le_right
    · linarith [min_le_left P.r P.δ,min_le_left (min P.r P.δ / 4) (1/10000000 : ℝ)]
    · linarith [min_le_right P.r P.δ,min_le_left (min P.r P.δ / 4) (1/10000000 : ℝ)]⟩

def Hits (s t : Finset (Space d)) (c : Space d) (R q : ℝ) :=
  ∀ x ∈ window s c R, ∃ y ∈ t, dist y x ≤ q

def Match (s t : Finset (Space d)) (c : Space d) (R q : ℝ) :=
  Hits s t c R q ∧ Hits t s c R q

structure Mates (P : Params) (s t : Finset (Space d)) (c : Space d) (R q : ℝ)
    (f : Space d → Space d) : Prop where
  small : Small P q
  h : Good P s c R
  g : Good P t c R
  chosen : ∀ x ∈ window s c R, f x ∈ t ∧ dist (f x) x ≤ q
  back : Hits t s c R q

theorem choose_mates (hq : Small P q) (h : Good P s c R) (g : Good P t c R)
    (ha : Match s t c R q) : ∃ f, Mates P s t c R q f := by
  let F (x y : Space d) := y ∈ t ∧ dist y x ≤ q
  exact ⟨fun x => Classical.epsilon (F x),hq,h,g,
    fun x hx => Classical.epsilon_spec (ha.1 x hx),ha.2⟩

namespace Mates
variable (a : Mates P s t c R q f)
include a

theorem unique (hx : x ∈ window s c R) (hy : y ∈ t) (he : dist x y ≤ q) : f x = y := by
  obtain ⟨h₁,h₂⟩ := a.chosen x hx
  by_contra hn
  linarith only [a.g.sep h₁ hy hn,he,h₂,dist_triangle (f x) x y,a.small.sep]

theorem injective (hx : x ∈ window s c R) (hy : y ∈ window s c R)
    (he : f x = f y) : x = y := by
  have h₁ := (a.chosen _ hx).2
  rw [he] at h₁
  by_contra hn
  linarith only [a.h.sep (in_window.mp hx).1 (in_window.mp hy).1 hn,h₁,
    (a.chosen _ hy).2,a.small.sep,dist_triangle x (f y) y,dist_comm x (f y)]

theorem onto (hy : y ∈ t) (hd : dist y c + q < R) :
    ∃ x ∈ window s c R, f x = y := by
  obtain ⟨x,hx,he⟩ := a.back y (in_window.mpr ⟨hy,by linarith [a.small.pos]⟩)
  have h' : x ∈ window s c R := in_window.mpr ⟨hx,by linarith [dist_triangle x y c]⟩
  exact ⟨x,h',a.unique h' hy he⟩

theorem edge (hx : x ∈ window s c R) (hy : y ∈ window s c R) :
    dist x y = P.r ↔ dist (f x) (f y) = P.r := by
  obtain ⟨hx',ha⟩ := a.chosen _ hx
  obtain ⟨hy',hb⟩ := a.chosen _ hy
  constructor
  · intro he
    have hn : f x ≠ f y := by
      intro h'
      rw [a.injective hx hy h',dist_self] at he
      linarith [P.hr]
    refine (a.g.gap _ hx' _ hy' hn).resolve_right ?_
    intro h'
    linarith only [h',ha,hb,a.small.gap,he,dist_triangle (f x) x (f y),
      dist_triangle x y (f y),dist_comm y (f y)]
  · intro he
    have hn : x ≠ y := by
      rintro rfl
      rw [dist_self] at he
      linarith [P.hr]
    refine (a.h.gap _ (in_window.mp hx).1 _ (in_window.mp hy).1 hn).resolve_right ?_
    intro h'
    linarith only [h',ha,hb,a.small.gap,he,dist_triangle x (f x) y,
      dist_triangle (f x) (f y) y,dist_comm x (f x)]

#print axioms edge
#print axioms onto
end Mates
end Sharpness.Packing.Rigid
