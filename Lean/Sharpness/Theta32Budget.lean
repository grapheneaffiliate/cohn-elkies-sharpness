import Sharpness.ThetaFinite

/-! Finite data for the weight sixteen lower bound. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
noncomputable section
namespace Sharpness.Packing.Asym.D32

def P (i : ℕ) : ℤ :=
  ([1,0,146880,64757760,4844836800,137695887360,2121555283200,
    21421110804480,158757684004800] : List ℤ)[i]?.getD 0

theorem budget_check : 4 * Cusp.budget 8 16320 3617 P < 16320 * (8+1)^(8-1) := by
  decide +kernel

theorem low_check : ∀ j ∈ Finset.Icc 2 (8:ℕ), (2:ℝ)*(j:ℝ)^(2*8-1) ≤ (P j:ℝ) := by
  intro j hj
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
  interval_cases j <;> norm_num [P]

theorem bern16 : bernoulli 16 = -3617/510 := by
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h8 : bernoulli 8 = -1/30 := by
    have ht := sum_bernoulli 9
    norm_num [Finset.sum_range_succ,Nat.choose,h7] at ht
    linarith only [ht]
  have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h10 : bernoulli 10 = 5/66 := by
    have ht := sum_bernoulli 11
    norm_num [Finset.sum_range_succ,Nat.choose,h7,h8,h9] at ht
    linarith only [ht]
  have h11 : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h12 : bernoulli 12 = -691/2730 := by
    have ht := sum_bernoulli 13
    norm_num [Finset.sum_range_succ,Nat.choose,h7,h8,h9,h10,h11] at ht
    linarith only [ht]
  have h13 : bernoulli 13 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h14 : bernoulli 14 = 7/6 := by
    have ht := sum_bernoulli 15
    norm_num [Finset.sum_range_succ,Nat.choose,h7,h8,h9,h10,h11,h12,h13] at ht
    linarith only [ht]
  have h15 : bernoulli 15 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have h16 : bernoulli 16 = -3617/510 := by
    have ht := sum_bernoulli 17
    norm_num [Finset.sum_range_succ,Nat.choose,h7,h8,h9,h10,h11,h12,h13,h14,h15] at ht
    linarith only [ht]
  exact h16

theorem bern_check : -(2 * (↑(2*8:ℕ) : ℂ) / bernoulli (2*8)) = (16320:ℂ)/3617 := by
  norm_num [bern16]

#print axioms budget_check
#print axioms low_check
#print axioms bern16
#print axioms bern_check
end Sharpness.Packing.Asym.D32
