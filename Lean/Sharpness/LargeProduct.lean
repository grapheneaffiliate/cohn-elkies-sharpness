import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A finite-product estimate for the Mellin strip

For d = 2k the gamma recurrence yields k linear factors. Reflect their
zeros across the right boundary of the strip. The resulting ratio on
the center line admits a uniform bound from k = 500 onward, even at
radius squared 9d/100. We telescope two tangent estimates for log to
bound the products, with the entire endpoint correction retained.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Sharpness.Mellin
open Real Finset

def stripFactor (k : ℕ) (a : ℝ) : ℝ :=
  ∏ j ∈ range k, (a + (j:ℝ)/k)

theorem stripFactor_pos (k : ℕ) {a : ℝ} (ha : 0 < a) : 0 < stripFactor k a :=
  prod_pos (fun _ _ => by positivity)

private def meanLog (a : ℝ) : ℝ := (a+1)*log (a+1) - a*log a - 1

private theorem step {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (he : t*(v-u) = 1) :
    log u ≤ t*(v*log v - u*log u) - 1 ∧
    t*(v*log v - u*log u) - 1 ≤ log v := by
  have f {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      t*a*(log b - log a) ≤ t*(b-a) := by
    rw [← log_div hb.ne' ha.ne']
    exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha))
      (mul_pos ht ha).le).trans_eq (by field_simp)
  constructor
  · linarith only [f hv hu,congrArg (fun x => x * log u) he,he]
  · linarith only [f hu hv,congrArg (fun x => x * log v) he,he]

private theorem stripFactor_log {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    log (stripFactor k a) ≤ k*meanLog a ∧
    k*meanLog a - (log (a+1) - log a) ≤ log (stripFactor k a) := by
  let x (j : ℕ) := a+(j:ℝ)/k
  have hp : 0 < (k:ℝ) := by positivity
  have hx (j : ℕ) : 0 < x j := by unfold x; positivity
  let f (j : ℕ) := x j * log (x j)
  have hs (j : ℕ) : log (x j) ≤ k*(f (j+1)-f j) - 1 ∧
      k*(f (j+1)-f j) - 1 ≤ log (x (j+1)) :=
    step (hx j) (hx (j+1)) hp (by unfold x; push_cast; field_simp; ring)
  have hsum : ∑ j ∈ range k, ((k:ℝ)*(f (j+1)-f j) - 1) = k * meanLog a := by
    rw [sum_sub_distrib, ← mul_sum, sum_range_sub, sum_const, card_range,nsmul_eq_mul]
    simp only [f,x,div_self hp.ne',Nat.cast_zero,zero_div,add_zero,meanLog]
    ring
  have he : ∑ j ∈ range k, log (x (j+1)) =
      (∑ j ∈ range k, log (x j)) + (log (a+1) - log a) := by
    have h := sum_range_sub (fun j => log (x j)) k
    rw [sum_sub_distrib] at h
    have h0 : x 0 = a := by simp [x]
    have h1 : x k = a+1 := by simp [x,hp.ne']
    rw [h1,h0] at h
    linarith
  change log (∏ j ∈ range k, x j) ≤ _ ∧ _ ≤ log (∏ j ∈ range k, x j)
  rw [log_prod (fun j _ => (hx j).ne'), ← hsum]
  refine ⟨sum_le_sum (fun j _ => (hs j).1),?_⟩
  rw [sub_le_iff_le_add, ← he]
  exact sum_le_sum (fun j _ => (hs j).2)

def stripBase : ℝ := 9*π/50

theorem stripBase_pos : 0 < stripBase := by unfold stripBase; positivity

private theorem mean_log_margin :
    log stripBase + 2*meanLog (3/2) - 2*meanLog (1/2) - meanLog 2 ≤ -11/500 := by
  let C := (99/175 : ℝ)
  have h : log stripBase ≤ log C :=
    log_le_log stripBase_pos (by unfold stripBase C; linarith [pi_lt_d4])
  let Q := C * (5/2)^5 * (1/2) * 2^2 / ((3/2)^6 * 3^3)
  have hq : 0 < Q := by unfold Q C; positivity
  have hm : log Q + 1 ≤ -11/500 := by
    have h0 := log_le_sub_one_of_pos (mul_pos hq (exp_pos 1))
    rw [log_mul hq.ne' (exp_pos 1).ne',log_exp] at h0
    unfold Q C at h0
    linarith only [h0,exp_one_lt_d9]
  have hc : 0 < C := by norm_num [C]
  unfold Q at hm
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul hc.ne' (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at hm
  unfold meanLog
  rw [show (3/2:ℝ)+1 = 5/2 by norm_num, show (1/2:ℝ)+1 = 3/2 by norm_num,
    show (2:ℝ)+1 = 3 by norm_num]
  push_cast at hm
  linarith only [h,hm]

private theorem endpoint :
    2*(log ((1/2:ℝ)+1) - log (1/2)) + (log (2+1) - log 2) ≤ 3 := by
  rw [← log_div (by positivity) (by positivity),← log_div (by positivity) (by positivity),
    show (2:ℝ) * log ((1/2+1)/(1/2)) = log (((1/2+1)/(1/2))^2) by
      rw [log_pow]; norm_num,
    ← log_mul (by positivity) (by positivity), log_le_iff_le_exp (by positivity)]
  have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3
  rw [← exp_natCast_mul] at h
  norm_num at h
  linarith only [h]

/-- Uniform finite product bound for the center line of the Mellin strip.
No limiting argument or numerical rounding is needed at the threshold. -/
theorem strip_product_bound {k : ℕ} (hk : 500 ≤ k) :
    stripBase^k / stripFactor k 2 * (stripFactor k (3/2) / stripFactor k (1/2))^2 ≤
      (1/32:ℝ)^2 := by
  have hk' : 0 < k := by omega
  have ht : (500:ℝ) ≤ k := by exact_mod_cast hk
  have hp := stripBase_pos
  have ha := stripFactor_pos k (show (0:ℝ) < 3/2 by norm_num)
  have hb := stripFactor_pos k (show (0:ℝ) < 1/2 by norm_num)
  have hc := stripFactor_pos k (show (0:ℝ) < 2 by norm_num)
  refine le_trans (b := exp (-8)) ?_ ?_
  · rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_div (by positivity) hc.ne',log_pow,log_pow,log_div ha.ne' hb.ne']
    push_cast
    have hA := (stripFactor_log hk' (show (0:ℝ) < 3/2 by norm_num)).1
    have hB := (stripFactor_log hk' (show (0:ℝ) < 1/2 by norm_num)).2
    have hC := (stripFactor_log hk' (show (0:ℝ) < 2 by norm_num)).2
    have hM := mul_le_mul_of_nonneg_left mean_log_margin (Nat.cast_nonneg (α := ℝ) k)
    have e := endpoint
    linear_combination 2*hA+2*hB+hC+hM+e+(11/500)*ht
  · have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8
    rw [← exp_natCast_mul] at h
    norm_num at h
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos 8)]
    linarith only [h]

#print axioms strip_product_bound

end Sharpness.Mellin
