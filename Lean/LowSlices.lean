import LowTensor
import Mathlib.Algebra.Ring.GeomSum

/-! Decomposition by one coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Sharpness.Packing.Li.Pack
open Finset Function
variable {n d w : ℕ}

theorem rep_mul_one (hw : 0 < w) (a : ℕ) :
    rep w a * (2^w - 1) + 1 = (2^w)^a := by
  have h : 1 < 2^w := one_lt_pow₀ (by decide) hw.ne'
  rw [rep_sum hw]
  simpa only [show 2^w-1+1 = 2^w by omega] using geom_sum_mul_add (2^w-1 : ℕ) a

theorem rep_mul (hw : 0 < w) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    rep w (a*b) = rep w a * rep (w*a) b := by
  have h : 1 < 2^w := one_lt_pow₀ (by decide) hw.ne'
  have h₂ := rep_mul_one (Nat.mul_pos hw ha) b
  rw [pow_mul] at h₂
  apply Nat.mul_right_cancel (show 0 < 2^w-1 by omega)
  have h₁ := rep_mul_one hw (a*b)
  have h₃ := rep_mul_one hw a
  have h₄ : (2^w)^a - 1 = rep w a * (2^w-1) := by omega
  rw [pow_mul] at h₁
  rw [h₄] at h₂
  nlinarith only [h₁,h₂]

variable [NeZero n]

theorem rep_gap (hw : 0 < w) (n : ℕ) [NeZero n] (j : Fin d) :
    rep (w*n^j.val) n * gap w n d j.val = rep w (n^d) := by
  have hn := NeZero.pos n
  unfold gap
  rw [← mul_assoc,mul_comm (rep _ n),← rep_mul hw (by positivity),← pow_succ,
      ← rep_mul hw (by positivity),← pow_add,show j.val+1+(d-(j.val+1))=d by omega]

def tile (n : ℕ) [NeZero n] (j : Fin d) : Finset (Grid n d) :=
  univ.filter (fun x => x j = 0)

def fiber (w : ℕ) (j : Fin d) (i : Fin n) (f : Grid n d → ℤ) :=
  ∑ x ∈ tile n j, f (update x j i) * place w (finFunctionFinEquiv x)

theorem index_step (j : Fin d) (i : Fin n) (x : Grid n d) (h : x j = 0) :
    (finFunctionFinEquiv (update x j i)).val = (finFunctionFinEquiv x).val + n^j.val*i.val := by
  rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply,← add_sum_erase _ _ (mem_univ j),
      ← add_sum_erase _ (fun k : Fin d => (x k).val*n^k.val) (mem_univ j),h,update_self]
  have ht : ∑ k ∈ univ.erase j, (update x j i k).val * n^k.val =
      ∑ k ∈ univ.erase j, (x k).val * n^k.val := by
    refine sum_congr rfl fun k hk => ?_
    rw [update_of_ne (mem_erase.mp hk).1]
  rw [ht,Fin.val_zero,zero_mul,zero_add,mul_comm,add_comm]

theorem split_fiber (w : ℕ) (j : Fin d) (i : Fin n) (f : Grid n d → ℤ) :
    fiber w j i f * (place w (n^j.val*i.val) : ℤ) =
    ∑ x : Grid n d with x j = i, f x * place w (finFunctionFinEquiv x) := by
  rw [fiber,sum_mul]
  unfold tile
  refine sum_bij' (fun x _ => update x j i) (fun x _ => update x j 0) ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp
  · intro x _
    simp
  · intro x hx
    rw [update_idem,← (mem_filter.mp hx).2,update_eq_self]
  · intro x hx
    rw [update_idem,← (mem_filter.mp hx).2,update_eq_self]
  · intro x hx
    rw [index_step j i x (mem_filter.mp hx).2,place_pow,place_pow,place_pow,pow_add,
      Nat.cast_mul,mul_assoc]

theorem pack_fibers (w : ℕ) (j : Fin d) (f : Grid n d → ℤ) :
    ipack w f = ∑ i : Fin n, fiber w j i f * place w (n^j.val*i.val) := by
  simp_rw [split_fiber]
  exact (sum_fiberwise univ (fun x : Grid n d => x j) _).symm

theorem spread_one (hw : 0 < w) (n j : ℕ) [NeZero n] :
    spread w n j (fun _ => 1) = rep (w*n^j) n := by
  have hn := NeZero.pos n
  rw [spread,total_eq,rep_sum (show 0 < w*n^j by positivity),← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [place_pow,pow_mul,pow_mul (2:ℕ) w (n^j),one_mul]

theorem tile_sum (hw : 0 < w) (n : ℕ) [NeZero n] (j : Fin d) :
    (∑ x ∈ tile n j, (place w (finFunctionFinEquiv x):ℤ)) = gap w n d j.val := by
  have hn := NeZero.pos n
  have h := pack_fibers w j (fun _ : Grid n d => 1)
  rw [ipack_repeated hw,one_mul,← rep_gap hw n j,Nat.cast_mul,← spread_one hw,
    spread,total_eq] at h
  simp only [fiber,one_mul] at h
  rw [← mul_sum,mul_comm] at h
  apply mul_right_cancel₀ _ h.symm
  have he := spread_one hw n j.val
  simp only [spread,total_eq,one_mul] at he
  rw [he]
  have hp := rep_gap hw n j
  have hr : 0 < rep w (n^d) := by
    rw [rep_sum hw]
    exact sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr (by positivity))
  exact_mod_cast left_ne_zero_of_mul (show rep (w*n^j.val) n * gap w n d j.val ≠ 0 by
    rw [hp];exact hr.ne')

#print axioms rep_gap
#print axioms pack_fibers
#print axioms tile_sum
end Sharpness.Packing.Li.Pack
