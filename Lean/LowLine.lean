import LowSlices

/-! Selecting a coordinate value by a bit mask. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sharpness.Packing.Li.Pack
open Finset Function
variable {n d w : ℕ} [NeZero n]

theorem fiber_const (hw : 0 < w) (j : Fin d) (i : Fin n) (c : ℤ) :
    fiber w j i (fun _ => c) = c * gap w n d j.val := by
  rw [fiber,← mul_sum,tile_sum hw]

theorem restricted (w : ℕ) (j : Fin d) (i : Fin n) (f : Grid n d → ℕ) :
    (box w (fun x => if x j = i then f x else 0) : ℤ) =
      fiber w j i (fun x => (f x:ℤ)) * (place w (n^j.val*i.val) : ℤ) := by
  rw [← ipack_coe,ipack,split_fiber]
  simp only [Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul,← sum_filter]

theorem mask_eq (hw : 0 < w) (j : Fin d) (i : Fin n) :
    block w n d j.val i.val = box w (fun x : Grid n d => if x j = i then 2^w-1 else 0) := by
  apply Nat.cast_injective (R:=ℤ)
  rw [restricted w j i (fun _ => 2^w-1),fiber_const hw,block,Nat.shiftLeft_eq,
    place_one,place,Nat.shiftLeft_eq,one_mul,Nat.cast_mul,Nat.cast_mul]

theorem line_eq {f : Grid n d → ℕ} (hw : 0 < w) (hf : ∀ x, f x < 2^w) (j : Fin d) (i : Fin n) :
    (line w n d j.val i.val (box w f) : ℤ) = fiber w j i (fun x => (f x:ℤ)) := by
  have hmask (x : Grid n d) : (if x j = i then 2^w-1 else 0) < 2^w := by
    have hp : 0 < 2^w := by positivity
    split <;> omega
  have hcut (x : Grid n d) :
      f x &&& (if x j = i then 2^w-1 else 0) = if x j = i then f x else 0 := by
    split
    · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hf x)]
    · simp
  have ht := restricted w j i f
  have hp : 0 < place w (n ^ j.val * i.val) := by rw [place_pow]; positivity
  have hu : 0 ≤ fiber w j i (fun x => (f x:ℤ)) := by
    unfold fiber
    exact sum_nonneg fun _ _ => by positivity
  rw [line,mask_eq hw j i,box_and hf hmask,Nat.shiftRight_eq_div_pow]
  simp_rw [hcut]
  have hn : box w (fun x => if x j = i then f x else 0) =
      (fiber w j i (fun x => (f x:ℤ))).toNat * place w (n^j.val*i.val) := by
    apply Nat.cast_injective (R:=ℤ)
    rw [ht,Nat.cast_mul,Int.toNat_of_nonneg hu]
  have he : 2^(w*(n^j.val*i.val)) = place w (n^j.val*i.val) := by
    rw [place,Nat.shiftLeft_eq,one_mul]
  rw [hn,he,Nat.mul_div_cancel _ hp,Int.toNat_of_nonneg hu]

theorem extract_line (hw : 0 < w) (f : Grid n d → ℤ) (c : ℕ)
    (hf : ∀ x, 0 ≤ f x + c ∧ f x + c < (2^w:ℕ)) (j : Fin d) (i : Fin n) :
    (line w n d j.val i.val (ipack w f + ↑(c * rep w (n^d))).toNat : ℤ) -
      ↑(c * gap w n d j.val) = fiber w j i f := by
  have h := ipack_box (w:=w) (f:=fun x => f x+c) (fun x => (hf x).1)
  have hc (x) := Int.toNat_of_nonneg (hf x).1
  have hb (x) : (f x + c).toNat < 2^w := by
    have := hf x
    omega
  rw [Nat.cast_mul,← ipack_offset hw,h,Int.toNat_natCast,line_eq hw hb]
  simp_rw [hc]
  rw [Nat.cast_mul,← fiber_const hw j i]
  simp only [fiber,add_mul,sum_add_distrib,add_sub_cancel_right]

theorem fiber_coord (hw : 0 < w) (j : Fin d) (u : ℕ → ℤ) :
    ipack w (fun x : Grid n d => u (x j)) = gap w n d j.val * spread w n j.val u := by
  rw [pack_fibers w j,spread,total_eq,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [fiber,update_self]
  rw [← mul_sum,tile_sum hw]
  ring

#print axioms mask_eq
#print axioms line_eq
#print axioms extract_line
#print axioms fiber_coord
end Sharpness.Packing.Li.Pack
