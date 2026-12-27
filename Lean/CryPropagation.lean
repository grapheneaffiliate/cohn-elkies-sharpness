import CryLattice

/-! Connectivity by contacts, obtained from the covering and bounded path lemmas. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon.Crystal
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {S T G : Motion d} {U V : Orth d} {K : ℝ}

variable {J : Space d → Prop}
def AlongEdges (r : ℝ) (X : Set (Space d)) (J : Space d → Prop) :=
  ∀ x ∈ X, ∀ y ∈ X, dist x y = r → J x → J y

theorem walk_property {n : ℕ} (he : AlongEdges r X J) (hs : (s : Set (Space d)) ⊆ X)
    (hw : Walk r s x n y) (hx : J x) : J y := by
  induction hw with
  | start _ => exact hx
  | step hw hz he' ih =>
    rcases he' with rfl | h
    · exact ih
    exact he _ (hs hw.endpoints.2) _ (hs hz) h ih

theorem short_propagate (h : Witness P f X) (he : AlongEdges P.r X J)
    (hx : x ∈ X) (hy : y ∈ X) (hd : dist x y ≤ 3*P.r) (hj : J x) : J y := by
  let R := ‖x‖ + ‖y‖ + 1
  have h₁ : ‖x‖ < R := by unfold R;linarith [norm_nonneg y]
  have h₂ : ‖y‖ < R := by unfold R;linarith [norm_nonneg x]
  obtain ⟨s,hs,hg⟩ := h.finite ((norm_nonneg _).trans_lt h₁) P.hr
  have hxs := hs.all x hx (by linarith [P.hr])
  have hys := hs.all y hy (by linarith [P.hr])
  exact walk_property he hs.sub (hg.paths x (in_window.mpr
    ⟨hxs,by rwa [dist_zero_right]⟩) y hys hd) hj

theorem propagate (h : Witness P f X) (he : AlongEdges P.r X J)
    (hx : x ∈ X) (hy : y ∈ X) (hj : J x) : J y := by
  have hr := P.hr
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x y / P.r)
  have hd : dist x y ≤ (n+3 : ℝ)*P.r := by
    linarith [(div_lt_iff₀ hr).mp hn]
  clear hn
  induction n generalizing x y with
  | zero =>
    norm_num at hd
    exact short_propagate h he hx hy hd hj
  | succ n ih =>
    let m := midpoint ℝ x y
    obtain ⟨z,hz,hz'⟩ := h.cover m
    have h₁ : dist x m = 2⁻¹ * dist x y := by
      unfold m
      rw [dist_left_midpoint,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h₂ : dist m y = 2⁻¹ * dist x y := by
      unfold m
      rw [dist_midpoint_right,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [Nat.cast_succ] at hd
    have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hr.le
    have hxz : dist x z ≤ (n+3 : ℝ)*P.r := by
      linarith only [hd,hn,hz',h₁,dist_triangle x m z]
    have hzy : dist z y ≤ (n+3 : ℝ)*P.r := by
      linarith only [hd,hn,hz',h₂,dist_comm z m,dist_triangle z m y]
    exact ih hz hy (ih hx hz hj hxz) hzy

#print axioms propagate
end Sharpness.Packing.Horizon.Crystal
