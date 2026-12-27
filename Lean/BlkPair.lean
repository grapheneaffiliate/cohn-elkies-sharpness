import BlkBudget

/-! Both clamped estimates run at reciprocal positive rates, including losses at the ends of each line. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


open scoped FourierTransform
variable {d : ℕ} {Z V : ℝ → Prop} {E : ℝ}

theorem reciprocal (hA : 0 < A) (hB : 0 < B) (hab : A*B = 4)
    (hZ : Blocks Z A D) (hV : Blocks V B E) (hs : D < A ∨ E < B) :
    ∃ s, 0 < s ∧ Rate Z s ∧ Rate V s⁻¹ := by
  obtain ⟨X,hX,hX',hz⟩ := available hZ
  obtain ⟨Y,hY,hY',hv⟩ := available hV
  have ha : 0 < 4/A^2 := by positivity
  have hb : 0 < 4/B^2 := by positivity
  have hx := ha.trans_le hX
  have hy := hb.trans_le hY
  have he : 4/A^2 * (4/B^2) = 1 := by rw [div_mul_div_comm,← mul_pow,hab];norm_num
  have hl : 1 < X*Y := by
    rw [← he]
    rcases hs with hs|hs
    · exact (mul_lt_mul_of_pos_right (hX' hs) hb).trans_le (mul_le_mul_of_nonneg_left hY hx.le)
    exact (mul_lt_mul_of_pos_left (hY' hs) ha).trans_le (mul_le_mul_of_nonneg_right hX hy.le)
  obtain ⟨s,h₁,h₂⟩ := exists_between (show 1/Y < X from (div_lt_iff₀ hy).mpr hl)
  have hp : 0 < s := (show 0 < 1/Y by positivity).trans h₁
  refine ⟨s,hp,hz s hp h₂,hv _ (inv_pos.mpr hp) ?_⟩
  rw [← one_div,div_lt_iff₀ hp,mul_comm]
  exact (div_lt_iff₀ hy).mp h₁

theorem paired_rates {φ : Space d → ℂ} (h : ShortPair φ) :
    ∃ s, 0 < s ∧ Rate (ShellZero φ) s ∧ Rate (ShellZero (𝓕 φ)) s⁻¹ := by
  obtain ⟨_,_,_,_,hA,hB,hab,hZ,hV,hs⟩ := h
  exact reciprocal hA hB hab hZ.toBlocks hV.toBlocks hs


#print axioms reciprocal
#print axioms paired_rates
end Sharpness.Packing.Clamp
