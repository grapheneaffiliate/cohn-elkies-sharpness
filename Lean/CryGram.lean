import CryBilinear

/-! Contact spanning forces Gram entries to be rational multiples of the squared contact radius. -/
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

theorem probe_zero (h : Witness P f X) (M : Op d)
    (hm : ∀ x ∈ X, ∀ y ∈ X, dist x y = P.r → ⟪M (x-y),x-y⟫ = 0)
    (v : Space d) : ⟪M v,v⟫ = 0 := by
  by_cases hv : v = 0
  · rw [hv,inner_zero_right]
  obtain ⟨s,hs,hg⟩ := h.finite P.hr P.hr
  have hp := norm_pos_iff.mpr hv
  have hh := Tangent.probe hg (mem_ball_self P.hr) M (le_refl 0)
    (fun x hx y hy he => by
      rw [hm x (hs.sub (in_window.mp hx).1) y (hs.sub hy) he,abs_zero])
    (direction_norm hp).le
  have he : |⟪M (direction v),direction v⟫| ≤ 0 :=
    le_of_not_gt fun hn => hh.not_gt (mul_pos P.hη hn)
  have ht := abs_nonpos_iff.mp he
  unfold direction at ht
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at ht
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (inv_ne_zero hp.ne'))).resolve_left
    (inv_ne_zero hp.ne')

theorem annihilate_gram (h : Witness P f X) (h₀ : 0 ∈ X)
    (g : ℝ →+ ℝ) (hg : g (P.r^2) = 0) (hx : x ∈ hullZ X) (hy : y ∈ hullZ X) :
    g ⟪x,y⟫ = 0 := by
  let _ := hull_discrete h h₀
  let _ := hull_lattice h h₀
  obtain ⟨M,hM⟩ := realize_gram (hullZ X) g
  have hm (u : Space d) (hu : u ∈ X) (v : Space d) (hv : v ∈ X)
      (hd : dist u v = P.r) : ⟪M (u-v),u-v⟫ = 0 := by
    have hw := sub_mem_hullZ hu hv
    rw [hM _ hw _ hw,real_inner_self_eq_norm_sq,← dist_eq_norm,hd,hg]
  have hz (v : Space d) (hv : v ∈ hullZ X) : g ⟪v,v⟫ = 0 :=
    (hM v hv v hv).symm.trans (probe_zero h M hm v)
  have he := hz (x+y) ((hullZ X).add_mem hx hy)
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm x y,
    map_add,map_add,map_add,hz _ hx,hz _ hy] at he
  linarith

theorem rational_gram (h : Witness P f X) (h₀ : 0 ∈ X)
    (hx : x ∈ hullZ X) (hy : y ∈ hullZ X) :
    ⟪x,y⟫ ∈ Submodule.span ℚ ({P.r^2} : Set ℝ) := by
  by_contra hn
  obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  have he : g (P.r^2) = 0 := hk (Submodule.mem_span_singleton_self _)
  let G := (Rat.castHom ℝ).toAddMonoidHom.comp g.toAddMonoidHom
  have hG : G (P.r^2) = 0 := by change (g (P.r^2) : ℝ) = 0;rw [he,Rat.cast_zero]
  have ha : (g ⟪x,y⟫ : ℝ) = 0 := annihilate_gram h h₀ G hG hx hy
  exact hg (Rat.cast_eq_zero.mp ha)

#print axioms rational_gram
end Sharpness.Packing.Horizon.Crystal
