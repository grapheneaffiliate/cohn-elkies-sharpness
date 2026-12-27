import BlkPiece

/-! Sharp interval rate, strict for a short first gap. A small sacrifice buys a zeroth-order term. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


def Coercive (A D H k ε : ℝ) : Prop :=
  ∀ {w f g h : ℝ → ℝ} {a b : ℝ}, Jet w f g h → Piece (Pin w f) A D H a b →
    k * energy g a b + ε * energy w a b ≤ energy h a b

theorem gain (hH : 0 < H) (hD : 0 < D) (hDA : D ≤ A) :
    ∃ K, (freq A)^2 ≤ K ∧ (D < A → (freq A)^2 < K) ∧
      ∀ k < K, ∃ ε, 0 < ε ∧ Coercive A D H k ε := by
  let u := (freq A)^2
  have hu : 0 < u := pow_pos (freq_pos (hD.trans_le hDA)) _
  have ex : ∃ K, u ≤ K ∧ (D < A → u < K) ∧
      ∀ {w f g h : ℝ → ℝ} {a b : ℝ}, Jet w f g h → Piece (Pin w f) A D H a b →
        K * energy g a b ≤ energy h a b := by
    by_cases hh : D < A
    · have hj : u < (freq D)^2 := pow_lt_pow_left₀ (freq_lt hD hh)
        (freq_pos (hD.trans hh)).le (by decide)
      have hc := cost_pos hH hD hj
      have hi := inv_pos.mpr hc
      refine ⟨u + (cost u H D)⁻¹,le_add_of_nonneg_right hi.le,
        fun _ => lt_add_of_pos_right _ hi,?_⟩
      intro w f g h a b p s
      have hl := (inv_mul_le_iff₀ hc).mpr (s.saving p hH hD hDA hu.le le_rfl hj)
      unfold defect at hl
      rw [add_mul]
      linarith only [hl]
    exact ⟨u,le_rfl,fun h => (hh h).elim,fun p s =>
      sub_nonneg.mp (p.clean (s.chain hDA) hu.le le_rfl)⟩
  obtain ⟨K,hk,hg,hf⟩ := ex
  refine ⟨K,hk,hg,?_⟩
  intro k h
  have hp := sub_pos.mpr h
  refine ⟨(K-k)*u/(2*H)^2,by positivity,?_⟩
  intro w f g h a b p s
  have ht := mul_le_mul_of_nonneg_left (s.lower p hH hDA) hp.le
  have hl : (K-k)*u/(2*H)^2 * energy w a b ≤ (K-k) * energy g a b := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change (K-k)*(u * _) ≤ _ at ht
    linarith only [ht]
  linarith only [hf p s,hl]


#print axioms gain
end Sharpness.Packing.Clamp
