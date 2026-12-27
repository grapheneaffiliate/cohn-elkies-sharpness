import LowCosPoly

/-! The cosine table uses quadrant reduction and a degree twenty expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace Sharpness.Packing.Li.Pack
open Real Finset

def freq (j : ℕ) := piN*j
def per (m : ℕ) := piD * (2*m)

noncomputable def phaseVal (m j : ℕ) : ℝ := 2*π*j/m

theorem cos_small {u v : ℕ} (hv : 0 < v) (hu : u ≤ v) :
    |(numer u v:ℝ) / denom v - Real.cos ((u:ℝ)/v)| ≤ 1/10^20 := by
  have hp : (u:ℝ)/v ≤ 1 := (div_le_one (by positivity : (0:ℝ)<v)).mpr (by exact_mod_cast hu)
  have hb : |(u:ℝ)/v| ≤ 1 := by rw [abs_of_nonneg (by positivity)];exact hp
  rw [numer_eq u hv,abs_sub_comm]
  apply le_trans (Real.abs_cos_sub_sum_range_le hb 11)
  apply le_trans (div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hb) (by positivity))
  norm_num [Nat.factorial]

theorem cos_four {u v : ℕ} (hv : 0 < v) (hu : u ≤ v) :
    |(quadZ (numer u v) (denom v):ℝ) / (denom v:ℝ)^4 -
      Real.cos (4*((u:ℝ)/v))| ≤ 36/10^20 := by
  have hq : 0 < denom v := Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  rw [quadZ_eq _ hq]
  have hh (z : ℝ) : Real.cos (2*z) = twice (Real.cos z) := by
    rw [Real.cos_two_mul,twice]
  have h₁ := twice_close (Real.abs_cos_le_one _) (by norm_num) (cos_small hv hu)
  rw [← hh] at h₁
  have h₂ := twice_close (Real.abs_cos_le_one _) (by norm_num) h₁
  rw [← hh,show 2 * (2 * ((u:ℝ)/v)) = 4 * (u/v) by ring] at h₂
  exact h₂.trans (by norm_num)

theorem quarter_bounds {m j : ℕ} (hm : 0 < m) (hj : j ≤ m/2) :
    0 < per m ∧ freq j ≤ per m ∧
    |4*((freq j:ℝ)/(per m:ℝ)) - phaseVal m j| ≤ 1/10^20 := by
  have hu : 2*j ≤ m := by omega
  refine ⟨by unfold per piD;positivity,by unfold freq piN per piD;omega,?_⟩
  have hp : |(piN:ℝ)/piD - π| ≤ 1/10^20 := by
    unfold piN piD
    norm_num
    exact abs_le.mpr (by constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20])
  have hx : (2*j:ℝ)/m ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ)<m)).mpr (by exact_mod_cast hu)
  rw [show 4*((freq j:ℝ)/(per m:ℝ)) - phaseVal m j =
      ((piN:ℝ)/piD - π) * (2*j/m) by
        unfold freq per phaseVal
        push_cast
        ring,abs_mul,abs_of_nonneg (show 0 ≤ (2*j:ℝ)/m by positivity)]
  exact (mul_le_mul hp hx (by positivity) (by positivity)).trans (by simp)

theorem cos_bound {m j : ℕ} (hm : 0 < m) (hj : j ≤ m/2) :
    |(quadZ (numer (freq j) (per m)) (denom (per m)):ℝ) / (denom (per m):ℝ)^4 -
      Real.cos (phaseVal m j)| ≤ 37/10^20 := by
  obtain ⟨hv,hu,hs⟩ := quarter_bounds hm hj
  apply le_trans (abs_sub_le _ (Real.cos (4*((freq j:ℝ)/(per m:ℝ)))) _)
  linarith [cos_four hv hu,(Real.abs_cos_sub_cos_le _ _).trans hs]

#print axioms cos_small
#print axioms cos_four
#print axioms quarter_bounds
#print axioms cos_bound
end Sharpness.Packing.Li.Pack
