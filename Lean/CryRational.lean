import CryPropagation

/-! Rationality of the motif by a maximum principle on contacts. -/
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

variable {g : Space d →ₗ[ℚ] ℚ}

theorem max_edges (h : Witness P f X) (hg : ∀ x ∈ X, g x ≤ g p) :
    AlongEdges P.r X (fun z => g z = g p) := by
  intro x hx y hy hd he
  let R := ‖x‖ + ‖y‖ + 1
  have h₁ : ‖x‖ < R := by unfold R;linarith [norm_nonneg y]
  have h₂ : ‖y‖ < R := by unfold R;linarith [norm_nonneg x]
  obtain ⟨s,hs,hb⟩ := h.finite ((norm_nonneg _).trans_lt h₁) P.hr
  have hxs := hs.all x hx (by linarith [P.hr])
  have hys := hs.all y hy (by linarith [P.hr])
  have hw : ∑ z ∈ contacts P.r s x, (x-z) = 0 :=
    hb.balance x (in_window.mpr ⟨hxs,by rwa [dist_zero_right]⟩)
  have hm := congrArg g hw
  rw [map_sum,map_zero] at hm
  simp only [map_sub,he] at hm
  have hh := (sum_eq_zero_iff_of_nonneg (fun z hz =>
    sub_nonneg.mpr (hg z (hs.sub (mem_contacts.mp hz).1)))).mp hm
  exact (sub_eq_zero.mp (hh y (mem_contacts.mpr ⟨hys,hd⟩))).symm

theorem annihilate (h : Witness P f X) (h₀ : 0 ∈ X)
    (hg : ∀ y ∈ periods X, g y = 0) (hx : x ∈ X) : g x = 0 := by
  obtain ⟨s,hs,hh⟩ := finite_cover h h₀
  obtain ⟨p,hp,hm⟩ := s.exists_max_image g (by
    obtain ⟨z,hz,_⟩ := hh 0 h₀
    exact ⟨z,hz⟩)
  have hm' (y : Space d) (hy : y ∈ X) : g y ≤ g p := by
    obtain ⟨z,hz,he⟩ := hh y hy
    have heq := hg _ he
    rw [map_sub,sub_eq_zero] at heq
    exact heq.trans_le (hm z hz)
  have hc (y : Space d) (hy : y ∈ X) : g y = g p :=
    propagate h (max_edges h hm') (hs hp) hy rfl
  exact (hc x hx).trans ((hc 0 h₀).symm.trans (map_zero g))

theorem in_rational_span (h : Witness P f X) (h₀ : 0 ∈ X)
    (hx : x ∈ X) : x ∈ Submodule.span ℚ (periods X : Set (Space d)) := by
  by_contra hn
  obtain ⟨g,hg,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  exact hg (annihilate h h₀ (g:=g) (fun _ hy => hker (Submodule.subset_span hy)) hx)

#print axioms in_rational_span
end Sharpness.Packing.Horizon.Crystal
