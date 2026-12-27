import FrmAverage

/-! The sharp pointwise weighted packing inequality for points separated by the square root of two. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


theorem weighted {ι : Type*} (s : Finset ι) (p : ι → Space n)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 ≤ ‖p i - p j‖^2) :
    ∑ i ∈ s, (1 - ‖p i‖ ^ 2) ≤ 1 := by
  classical
  by_cases h0 : s = ∅
  · simp [h0]
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h0)
  have he (i) (hi : i ∈ s) :
      ∑ j ∈ s, (1 - ‖p i - p j‖^2/2) ≤ 1 := by
    rw [← add_sum_erase _ _ hi]
    apply add_le_of_le_of_nonpos
    · simp
    · apply sum_nonpos
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      linarith [h i hi j hj hne.symm]
  have hl := sum_le_sum he
  have hz : 0 ≤ ⟪∑ i ∈ s, p i,∑ i ∈ s, p i⟫ := real_inner_self_nonneg
  rw [sum_inner] at hz
  simp_rw [inner_sum] at hz
  simp only [norm_sub_sq_real,sum_add_distrib,
    sum_sub_distrib,sum_const,nsmul_eq_mul, ← sum_div,← mul_sum] at hl
  apply le_of_mul_le_mul_left _ hp
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith


#print axioms weighted
end Sharpness.Packing.Frame
