import CryOrbit

/-! A symmetry fixing the root with sufficiently small rotation is trivial. -/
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

theorem inside_positive (h : Witness P f X) (hx : x ≠ 0) :
    ∃ y ∈ X, ‖y‖ ≤ 3 * P.r ∧ 0 < ⟪x,y⟫ := by
  have hp := norm_pos_iff.mpr hx
  let e := direction x
  have he : ‖e‖ = 1 := direction_norm hp
  let z := (2*P.r) • e
  have hr := P.hr
  have hz : ‖z‖ = 2*P.r := by
    unfold z
    rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
  obtain ⟨y,hy,hd⟩ := h.cover z
  have hz' : ⟪e,z⟫ = 2*P.r := by
    unfold z
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
  have he' : 0 < ⟪e,y⟫ := by
    linarith only [hr,hd,hz',(abs_le.mp (height_change he z y)).1]
  refine ⟨y,hy,?_,?_⟩
  · linarith only [hz,hd,dist_triangle y z 0,dist_comm z y,dist_zero_right z,dist_zero_right y]
  have hx' : ‖x‖ • e = x := smul_inv_smul₀ hp.ne' _
  simpa only [← real_inner_smul_left,hx'] using mul_pos hp he'

def Trivial (O : Orth d) := ∀ x, O x = x

theorem fixes_ball (h : Witness P f X)
    (hf : ∀ y ∈ X, ‖y‖ ≤ 3 * P.r → O y = y) : Trivial O := by
  intro x
  by_contra hn
  obtain ⟨y,hy,hd,hp⟩ := inside_positive h (sub_ne_zero.mpr hn)
  rw [inner_sub_left,show ⟪O x,y⟫ = ⟪x,y⟫ by
    simpa only [hf y hy hd] using O.inner_map_map x y,sub_self] at hp
  exact (lt_irrefl _) hp

theorem discrete (h : Witness P f X) (h₀ : 0 ∈ X) (hs : Preserves X S)
    (ht : Tilt S.O (1/16)) (hb : ‖S.b‖ < P.r) : Trivial S.O := by
  have h₁ : S.b ∈ X := by rw [← motion_zero,hs];exact h₀
  have h₂ : S.b = 0 := by
    by_contra hn
    exact hb.not_ge (by simpa only [dist_zero_right] using h.sep h₁ h₀ hn)
  apply fixes_ball h
  intro y hy hd
  have h₃ : S.O y ∈ X := by
    have hy' := (hs y).mpr hy
    change S.O y + S.b ∈ X at hy'
    rwa [h₂,add_zero] at hy'
  by_contra hn
  have hm : P.r ≤ dist (S.O y) y := h.sep h₃ hy hn
  rw [dist_eq_norm] at hm
  linarith [ht y,P.hr]

#print axioms discrete
end Sharpness.Packing.Horizon.Crystal
