import Sharpness.ThetaTable

/-! A denominator-cleared verification of the two Bernoulli values. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Sharpness.Packing.Asym.FiniteWeights
open Tables Finset

def testBern (r : Row) (d N : ℕ) : Bool :=
  (List.range (N+1)).all fun n =>
    partialSum (fun i => ((n+1).choose i : ℤ) * el r i) (n+1) == if n=0 then (d:ℤ) else 0

theorem testBern_spec {r : Row} {d N : ℕ} (hs : testBern r d N = true)
    (n : ℕ) (hn : n ≤ N) : (d:ℚ) * bernoulli n = (el r n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hv : partialSum (fun i => ((n+1).choose i : ℤ) * el r i) (n+1) =
        if n=0 then (d:ℤ) else 0 := eq_of_beq (List.all_eq_true.mp hs n (List.mem_range.mpr (by omega)))
    rw [partialSum_eq] at hv
    have ht := congrArg (Int.cast (R:=ℚ)) hv
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, apply_ite (Int.cast (R:=ℚ)),
        Int.cast_zero] at ht
    have hh := congrArg (fun x : ℚ => (d:ℚ)*x) (sum_bernoulli (n+1))
    have he : (∑ i ∈ range (n+1), ((n+1).choose i : ℚ)*((d:ℚ)*bernoulli i)) =
        ∑ i ∈ range (n+1), ((n+1).choose i : ℚ) * (el r i : ℚ) := by
      rw [ht]
      simpa only [mul_sum,mul_left_comm (d:ℚ),show (n+1 = 1) = (n=0) by simp,
        mul_ite,mul_one,mul_zero] using hh
    rw [sum_range_succ,sum_range_succ,Nat.choose_succ_self_right] at he
    have heq : (∑ i ∈ range n, ((n+1).choose i : ℚ)*((d:ℚ)*bernoulli i)) =
        ∑ i ∈ range n, ((n+1).choose i : ℚ) * (el r i : ℚ) := by
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi;omega)]
    rw [heq] at he
    exact mul_left_cancel₀ (by positivity : ((n+1:ℕ):ℚ) ≠ 0) (add_left_cancel he)

def bernRow : Row := [7420738134810, -3710369067405, 1236789689135, 0, -247357937827, 0, 176684241305, 0, -247357937827, 0, 562177131425, 0, -1878289396027, 0, 8657527823945, 0, -52629038889427, 0, 407926716490865, 0, -3926492443810027, 0, 45950124679644185, 0, -642489386001245827, 0, 10578389600509635905, 0, -202573024297797980827, 0, 4464174132126822658025, 0, -112174220870690446495027, 0, 3188057765036785838742545, 0, -101750602671765022556964427]

theorem verified : testBern bernRow 7420738134810 36 = true := by decide +kernel

theorem bern24 : bernoulli 24 = -236364091/2730 := by
  have ht := testBern_spec verified 24 (by decide)
  norm_num [bernRow,el] at ht
  linarith only [ht]

theorem bern36 : bernoulli 36 = -26315271553053477373/1919190 := by
  have ht := testBern_spec verified 36 (by decide)
  norm_num [bernRow,el] at ht
  linarith only [ht]

#print axioms testBern_spec
#print axioms verified
#print axioms bern24
#print axioms bern36
end Sharpness.Packing.Asym.FiniteWeights
