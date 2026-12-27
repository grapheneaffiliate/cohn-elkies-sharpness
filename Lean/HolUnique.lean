import HolAtom

/-! Half-space uniqueness for separated point sets with the same open spectral region. -/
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

variable {D W C : ℝ} {m : Space d → Space d}

variable {h : Space d → ℂ} {v ξ : Space d}

theorem away (hr : 0 < r) (hs : Separated r X) (hx : x ∉ X) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ X, a ≤ dist y x := by
  by_cases hn : ∃ y ∈ X, dist y x < r/2
  · obtain ⟨y,hy,he⟩ := hn
    have hd : y ≠ x := by rintro rfl;exact hx hy
    refine ⟨dist y x,dist_pos.mpr hd,fun v hv => ?_⟩
    rcases eq_or_ne y v with h|h
    · rw [h]
    linarith only [hs hy hv h,he,dist_triangle y x v,dist_comm x v]
  push Not at hn
  exact ⟨r/2,half_pos hr,hn⟩

abbrev ident (d : ℕ) : Orth d := LinearIsometryEquiv.refl ℝ _

theorem Tail.translate (h : Tail e X Y D W q) (c : Space d) :
    Tail e (move (ident d) c X) (move (ident d) c Y) (D+|⟪e,c⟫|) W q := by
  rintro k _ ⟨x,hx,rfl⟩ he
  change ⟪e,x-c⟫ < _ at he
  rw [inner_sub_right] at he
  obtain ⟨y,hy,hd⟩ := h k x hx (by linarith only [he,le_abs_self ⟪e,c⟫])
  exact ⟨_,⟨y,hy,rfl⟩,by rwa [shift_dist]⟩

theorem tail_subset (hr : 0 < r) (hs : Separated r X) (ht : Separated r Y) (he : ‖e‖ = 1)
    (hd : 0 ≤ D) (hw : 0 < W) (hq : 0 < q) (hq' : q ≤ 1) (hqr : 2*q < r)
    (h₁ : Tail e X Y D W q) (h₂ : Tail e Y X D W q)
    (hh : High h) (hx : Spectral h X) (hy : Spectral h Y) : X ⊆ Y := by
  intro c hc
  by_contra hn
  obtain ⟨a,ha,hb⟩ := away hr ht hn
  have hs' := move_sep hs (ident d) c
  have ht' := move_sep ht (ident d) c
  refine detect_origin hr hs' ht'
    (fun _ hl => detection hr hs' ht' he (by positivity) hw hq hq' hqr
      (h₁.translate c) (h₂.translate c) hh (hx.move_frame hh.radial _ _)
      (hy.move_frame hh.radial _ _) hl) (move_root _ hc) ha ?_
  rintro _ ⟨y,hy',rfl⟩
  rw [← dist_zero_right,shift_norm]
  exact hb _ hy'

theorem halfspace (hr : 0 < r) (hs : Separated r X) (ht : Separated r Y) (he : ‖e‖ = 1)
    (hd : 0 ≤ D) (hw : 0 < W) (hq : 0 < q) (hq' : q ≤ 1) (hqr : 2*q < r)
    (h₁ : Tail e X Y D W q) (h₂ : Tail e Y X D W q)
    (hh : High h) (hx : Spectral h X) (hy : Spectral h Y) : X = Y :=
  Set.Subset.antisymm
    (tail_subset hr hs ht he hd hw hq hq' hqr h₁ h₂ hh hx hy)
    (tail_subset hr ht hs he hd hw hq hq' hqr h₂ h₁ hh hy hx)

#print axioms halfspace
end Boundary
end Sharpness.Packing.Horizon
