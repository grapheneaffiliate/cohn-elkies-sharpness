import FrmRadial

/-! A strict rational check after reduction to powers of pi. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset Module
open scoped Topology RealInnerProductSpace Real ENNReal
namespace Sharpness.Packing.Frame
variable {d n k : ℕ} {L : Submodule ℤ (Space 8)} {x y u v w : Space 8}


theorem tent_large (hn : 0 < n) (hk : n ≤ 7) :
    1 < ∫ p : Space n, tent p := by
  rw [tent_volume hn,measureReal_def]
  have h2 := pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide : 2 ≠ 0)
  have h3 := pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide : 3 ≠ 0)
  interval_cases n
  · rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp [Space])]
    simp only [Space,finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by norm_num [Nat.factorial, Nat.doubleFactorial])]
    norm_num [Nat.factorial, Nat.doubleFactorial]
  · rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp [Space])]
    simp only [Space,finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by norm_num [Nat.factorial, Nat.doubleFactorial] ; positivity)]
    norm_num [Nat.factorial, Nat.doubleFactorial]
    nlinarith [Real.pi_gt_d2,Real.pi_pos,h2,h3]
  · rw [InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by simp [Space])]
    simp only [Space,finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by norm_num [Nat.factorial, Nat.doubleFactorial] ; positivity)]
    norm_num [Nat.factorial, Nat.doubleFactorial]
    nlinarith [Real.pi_gt_d2,Real.pi_pos,h2,h3]
  · rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp [Space])]
    simp only [Space,finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by norm_num [Nat.factorial, Nat.doubleFactorial] ; positivity)]
    norm_num [Nat.factorial, Nat.doubleFactorial]
    nlinarith [Real.pi_gt_d2,Real.pi_pos,h2,h3]
  · rw [InnerProductSpace.volume_ball_of_dim_odd (k := 2) (by simp [Space])]
    simp only [Space,finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by norm_num [Nat.factorial, Nat.doubleFactorial] ; positivity)]
    norm_num [Nat.factorial, Nat.doubleFactorial]
    nlinarith [Real.pi_gt_d2,Real.pi_pos,h2,h3]
  · rw [InnerProductSpace.volume_ball_of_dim_even (k := 3) (by simp [Space])]
    simp only [Space,finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by norm_num [Nat.factorial, Nat.doubleFactorial] ; positivity)]
    norm_num [Nat.factorial, Nat.doubleFactorial]
    nlinarith [Real.pi_gt_d2,Real.pi_pos,h2,h3]
  · rw [InnerProductSpace.volume_ball_of_dim_odd (k := 3) (by simp [Space])]
    simp only [Space,finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by norm_num [Nat.factorial, Nat.doubleFactorial] ; positivity)]
    norm_num [Nat.factorial, Nat.doubleFactorial]
    nlinarith [Real.pi_gt_d2,Real.pi_pos,h2,h3]

theorem tent_lintegral (hn : 0 < n) (hk : n ≤ 7) :
    1 < ∫⁻ p : Space n, ENNReal.ofReal (tent p) := by
  have h := tent_large hn hk
  rw [integral_eq_lintegral_of_nonneg_ae (f := @tent n) (Eventually.of_forall fun _ => le_max_right _ _)
    (show AEStronglyMeasurable (@tent n) volume by unfold tent; fun_prop)] at h
  exact lt_of_not_ge fun hh => h.not_ge (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hh)


#print axioms tent_large
#print axioms tent_lintegral
end Sharpness.Packing.Frame
