import LowAction

/-! The top bit tests an inequality in every block. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Sharpness.Packing.Li.Pack
open Finset
variable {n d w W D : ℕ}

theorem half_pos (w : ℕ) : 0 < half w := by unfold half; positivity

theorem high_bit (hw : 0 < w) {k : ℕ} (hk : k < 2^w) :
    k &&& half w = if half w ≤ k then half w else 0 := by
  unfold half
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : w-1 = i
  · subst i
    rw [Nat.testBit_two_pow_self,Bool.and_true]
    split
    · next h =>
        rw [Nat.testBit_two_pow_self]
        exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h (by
          rw [show w-1+1=w by omega];exact hk)
    · next h =>
        rw [Nat.testBit_lt_two_pow (lt_of_not_ge h)]
        simp
  · rw [Nat.testBit_two_pow_of_ne hi,Bool.and_false]
    split <;> simp [Nat.testBit_two_pow_of_ne hi]

theorem top_ok (hw : 0 < w) {f : Grid n d → ℤ} {c : ℕ}
    (hf : ∀ x, 0 ≤ f x + (↑(half w - c) : ℤ) ∧ f x + (↑(half w - c) : ℤ) < (2^w:ℕ))
    (hc : c ≤ half w)
    (h : ((ipack w f + ↑((half w-c)*rep w (n^d))).toNat &&& (half w * rep w (n^d))) =
      half w * rep w (n^d)) (x : Grid n d) :
    (c : ℤ) ≤ f x := by
  have he := ipack_box (w:=w) (f:=fun x => f x+↑(half w - c)) (fun x => (hf x).1)
  have hf' (x) : (f x+↑(half w - c)).toNat < 2^w := by have := hf x;omega
  have hh (x : Grid n d) : half w < 2^w := by have := split_base hw; have := half_pos w;omega
  rw [Nat.cast_mul,← ipack_offset hw,he,Int.toNat_natCast,← box_repeated hw n d] at h
  have h' := congrArg (fun s => unpack w s x) h
  simp only [unpack,get_and] at h'
  change unpack w _ x &&& unpack w _ x = unpack w _ x at h'
  rw [unpack_box hf',unpack_box hh,high_bit hw (hf' x)] at h'
  have := half_pos w
  split at h' <;> omega

variable [NeZero n]

theorem transform_spec (hw : 0 < w) (hd : 0 < D) {M : ℕ → ℕ → ℤ} (hm : bounded n D M)
    {f : Grid n d → ℤ} (hc : W * (n*D)^d + margins n d W D < half w)
    (hf : ∀ x, |f x| ≤ W) {A : ℕ} (ha : (A:ℤ) = ipack w f)
    (ht : transformOk w n d W D M A = true) (x : Grid n d) :
    (margins n d W D : ℤ) ≤ iter M f d x := by
  unfold transformOk at ht
  have h := eq_of_beq ht
  rw [fold_eq hw hd hm (by omega) hf ha le_rfl] at h
  refine top_ok hw ?_ (by omega) h x
  intro y
  have hb := abs_le.mp (iter_bound hm hf le_rfl y)
  have := split_base hw
  omega

theorem sphere_formula (hw : 0 < w) (n d q : ℕ) [NeZero n] (hq : q ≤ half w)
    (hn : (half w - q) + d*n^2 < 2^w) :
    sphere w n d q =
      box w (fun x : Grid n d => if q ≤ ∑ j, (x j).val^2 then 1 else 0) := by
  let r : Grid n d → ℕ := fun x => ∑ j, (x j).val^2
  have hre (x) : r x ≤ d*n^2 := by
    calc
      _ ≤ ∑ _ : Fin d, n^2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (x i).isLt.le 2
      _ = _ := by simp
  have he : total (fun j => (gap w n d j:ℤ) * spread w n j (fun i => (i:ℤ)^2)) d =
      (box w r:ℤ) := by
    rw [total_eq,← ipack_coe]
    simp_rw [← fiber_coord hw]
    simp only [ipack,r,Nat.cast_sum,Nat.cast_pow,sum_mul]
    rw [sum_comm]
  have hfn (x : Grid n d) : r x + (half w-q) < 2^w := by have := hre x;omega
  have hfh (_ : Grid n d) : half w < 2^w := by have := split_base hw; have := half_pos w;omega
  have hadd : box w r + (half w-q)*rep w (n^d) = box w (fun x => r x+(half w-q)) := by
    rw [← box_repeated hw n d]
    simp only [box,add_mul,sum_add_distrib]
  dsimp only [sphere]
  rw [he,Int.toNat_natCast,hadd,← box_repeated hw n d,box_and hfn hfh,Nat.shiftRight_eq_div_pow]
  have hs (x : Grid n d) : (r x + (half w-q)) &&& half w =
      (if q ≤ r x then 1 else 0) * half w := by
    rw [high_bit hw (hfn x)]
    split <;> split <;> simp <;> omega
  simp_rw [hs]
  have hf (g : Grid n d → ℕ) : box w (fun x => g x * half w) = box w g * half w := by
    rw [box,box,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hf,show 2^(w-1) = half w by rfl,Nat.mul_div_cancel _ (half_pos w)]

#print axioms high_bit
#print axioms transform_spec
#print axioms sphere_formula
end Sharpness.Packing.Li.Pack
