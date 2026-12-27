import BlkSpread
import BlkEntry

/-! A clamped block is coercive with strict gain from its first gap. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


structure Piece (Z : ℝ → Prop) (A D H a b : ℝ) : Prop where
  start : Z a
  width : b ≤ a+H
  head : ∃ z, a < z ∧ z ≤ a+D ∧ Chain Z A z b

variable {Z : ℝ → Prop}

theorem Piece.chain (s : Piece Z A D H a b) (h : D ≤ A) : Chain Z A a b := by
  obtain ⟨z,hz,hD,hc⟩ := s.head
  exact prepend s.start hz (hD.trans (by gcongr)) hc

theorem Piece.lt (s : Piece Z A D H a b) : a < b := by
  obtain ⟨z,hz,_,hc⟩ := s.head
  exact hz.trans_le hc.ends.2.2

def cost (k H D : ℝ) := 2*H*(2*D / margin D k) + (2*H)^2

theorem cost_pos (hH : 0 < H) (hD : 0 < D) (hK : k < (freq D)^2) :
    0 < cost k H D := by
  have hp := margin_pos hD hK
  unfold cost
  positivity

theorem Piece.saving (s : Piece (Pin w f) A D H a b) (p : Jet w f g h)
    (hH : 0 < H) (hD : 0 < D) (hDA : D ≤ A)
    (hk : 0 ≤ k) (hK : k ≤ (freq A)^2) (hS : k < (freq D)^2) :
    energy g a b ≤ cost k H D * defect g h k a b := by
  obtain ⟨z,hz,hg,hc⟩ := s.head
  obtain ⟨y,hy,he⟩ := p.entry s.start hc.ends.1 hz hg hk hS
  have hd : defect g h k a z ≤ defect g h k a b := by
    rw [← defect_add p.cg p.last k a z b]
    exact le_add_of_nonneg_right (p.clean hc hk hK)
  have hp := margin_pos hD hS
  refine (p.spread hk hH s.width (show y ∈ Set.Icc a b from
    ⟨hy.1,hy.2.trans hc.ends.2.2⟩)).trans ?_
  unfold cost
  rw [add_mul,mul_assoc (2*H)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hd (by positivity))) (by positivity))
    (mul_le_mul_of_nonneg_left (p.along (s.chain hDA) hk hK).2 (sq_nonneg _))

theorem Piece.lower (s : Piece (Pin w f) A D H a b) (p : Jet w f g h)
    (hH : 0 < H) (hDA : D ≤ A) :
    (freq A)^2 * energy w a b ≤ (2*H)^2 * energy g a b :=
  calc
    _ ≤ (freq A)^2 * ((2*H)^2 * energy f a b) :=
      mul_le_mul_of_nonneg_left (p.low s.start hH s.lt.le s.width) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (p.along (s.chain hDA) (sq_nonneg _) le_rfl).1
        (sq_nonneg _)


#print axioms Piece.saving
#print axioms Piece.lower
end Sharpness.Packing.Clamp
