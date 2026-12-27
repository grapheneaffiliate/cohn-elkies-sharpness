import CryPeriods

/-! Small rotations commute as full motions, and the translations form a relatively dense set. -/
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

theorem shift_commute (h : Witness P f X) (h₀ : 0 ∈ X)
    (hs : Preserves X S) (ht : Preserves X T)
    (hs' : Tilt S.O (1/16)) (ht' : Tilt T.O (1/16)) :
    S.O T.b-T.b = T.O S.b-S.b := by
  have ho := bracket_pure h h₀ hs ht hs' ht'
  have hp := period_of_symm (hs.bracket ht) ho
  have hb := bracket_shift S T
  rw [ho _,sub_self,sub_zero] at hb
  have ha := fixed_orthogonal (period_fixed h h₀ hs hs' hp) T.b
  have hc := fixed_orthogonal (period_fixed h h₀ ht ht' hp) S.b
  have he : ⟪(S.O T.b-T.b)-(T.O S.b-S.b),(bracket S T).b⟫ = 0 := by
    rw [inner_sub_left,ha,hc,sub_self]
  rw [← hb] at he
  have hd : (bracket S T).b = 0 := inner_self_eq_zero.mp he
  exact sub_eq_zero.mp (hb.symm.trans hd)

theorem displacement_bounded (h : Witness P f X) (h₀ : 0 ∈ X) (hs : Preserves X S)
    (hs' : Tilt S.O (1/16))
    (hh : ∀ x : Space d, ∃ T : Motion d,
       Preserves X T ∧ Tilt T.O (1/16) ∧ dist x T.b ≤ K) (x : Space d) :
    ‖S.O x-x‖ ≤ 2*K+‖S.b‖ := by
  obtain ⟨T,ht,ht',hx⟩ := hh x
  have hd : dist (S.O T.b) T.b ≤ ‖S.b‖ := by
    rw [dist_eq_norm,shift_commute h h₀ hs ht hs' ht']
    linarith only [ht' S.b,norm_nonneg S.b]
  rw [← dist_eq_norm]
  linarith only [hd,hx,S.O.dist_map x T.b,dist_comm x T.b,dist_triangle (S.O x) (S.O T.b) T.b,
    dist_triangle (S.O x) T.b x]

theorem trivial_of_bounded (h : ∀ x, ‖O x-x‖ ≤ b) : Trivial O := by
  intro x
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hb := (norm_nonneg _).trans (h x)
  let c := (b+1)/‖O x-x‖
  have hc : 0 < c := by unfold c;positivity
  have ht := h (c • x)
  rw [map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hc.le,
    show c * ‖O x-x‖ = b+1 from div_mul_cancel₀ _ hp.ne'] at ht
  linarith

def RelDense (X : Set (Space d)) := ∃ K : ℝ, 0 < K ∧ ∀ x, ∃ y ∈ X, dist x y ≤ K

theorem period_cover (h : Witness P f X) (h₀ : 0 ∈ X) :
    RelDense (periods X : Set (Space d)) := by
  obtain ⟨K,hk,hh⟩ := fine_orbit h (by norm_num : 0 < (1:ℝ)/16)
  refine ⟨K,hk,fun x => ?_⟩
  obtain ⟨S,hs,hs',hx⟩ := hh x
  exact ⟨S.b,period_of_symm hs (trivial_of_bounded (displacement_bounded h h₀ hs hs' hh)),hx⟩

#print axioms shift_commute
#print axioms period_cover
end Sharpness.Packing.Horizon.Crystal
