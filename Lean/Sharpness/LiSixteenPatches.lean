import Sharpness.LiSixteen
import Sharpness.CESelection

/-! A finite-code obstruction to normalized shell index one. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace Sharpness.Packing.Li
variable {d : ℕ}

theorem unit_sq_gt_two (hd : 16 ≤ d) (he : Even d) :
    2 < unitRadius d ^ 2 := by
  have hd' : 0 < d := by omega
  have hb := sqrt_two_lower hd he
  rw [lp_scale d (unitRadius d) _ (unitRadius_pos d) (by positivity),lp_unit d hd',mul_one] at hb
  have h : Real.sqrt 2 < unitRadius d := by
    by_contra! hle
    have hq := (div_le_one (Real.sqrt_pos.mpr (show (0:ℝ)<2 by norm_num))).mpr hle
    have hp := pow_le_one₀
      (div_nonneg (unitRadius_pos d).le (Real.sqrt_nonneg _)) hq (n := d)
    exact (by norm_num : ¬ (8:ℝ) ≤ 1) (hb.trans hp)
  exact (Real.sqrt_lt' (unitRadius_pos d)).mp h

theorem patch_index_two (hd : 16 ≤ d) (hp : Patches d (unitRadius d)) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ d/24+1 ∧ unitRadius d ^ 2 = 2*n := by
  have hd' : 0 < d := by omega
  have h8 := (patches_force hd' hp).1
  have he : Even d := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 8) h8)
  have hb := unit_sq_gt_two hd he
  obtain ⟨n,hn,hu,hq⟩ := patch_index hd' hp
  refine ⟨n,?_,hu,hq⟩
  by_contra! h
  have heq : n = 1 := by omega
  rw [heq] at hq
  norm_num at hq
  exact (ne_of_gt hb) hq

theorem no_patches_sixteen : ¬ Patches 16 (unitRadius 16) := by
  intro hp
  obtain ⟨n,hn,hu,_⟩ := patch_index_two le_rfl hp
  omega

#print axioms unit_sq_gt_two
#print axioms patch_index_two
#print axioms no_patches_sixteen
end Sharpness.Packing.Li
