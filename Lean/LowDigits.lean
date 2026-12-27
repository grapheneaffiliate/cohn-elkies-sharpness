import LowPack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Integer coefficients in a finite string of binary blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Sharpness.Packing.Li.Pack
open Finset

variable {w B N : ℕ}

theorem place_pow (w i : ℕ) : place w i = (2^w)^i := by
  rw [place,Nat.shiftLeft_eq,one_mul,pow_mul]

theorem place_one (w : ℕ) : place w 1 = 2^w := by rw [place_pow,pow_one]

theorem rep_sum (hw : 0 < w) (k : ℕ) :
    rep w k = ∑ i ∈ range k, (2^w)^i := by
  have hp : 1 < 2^w := one_lt_pow₀ (by decide) hw.ne'
  have he (n : ℕ) : (2^w-1) * (∑ i ∈ range n, (2^w)^i) + 1 = (2^w)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,pow_succ]
      have ht : 2^w = (2^w-1)+1 := by omega
      nlinarith only [ih,congrArg (fun z => z*(2^w)^n) ht]
  unfold rep
  rw [place_pow,place_one,← he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]

theorem total_eq (f : ℕ → ℤ) (k : ℕ) :
    total f k = ∑ i : Fin k, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total,sum_range_succ,ih]

def digits (B N : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range N, f i * B^i

def get (B i A : ℕ) := (A / B^i) % B

theorem digits_succ (B k : ℕ) (f : ℕ → ℕ) :
    digits B (k+1) f = f 0 + B * digits B k (fun i => f (i+1)) := by
  rw [digits,sum_range_succ',digits,mul_sum,add_comm,pow_zero,mul_one]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ];ring

theorem get_succ (B k A : ℕ) : get B (k+1) A = get B k (A/B) := by
  rw [get,get,pow_succ',Nat.div_div_eq_div_mul]

theorem get_digits {f : ℕ → ℕ} (hb : 0 < B) (hf : ∀ i < N, f i < B)
    {j : ℕ} (hj : j < N) : get B j (digits B N f) = f j := by
  induction N generalizing f j with
  | zero => omega
  | succ k ih =>
    have h0 := hf 0 (by omega)
    rw [digits_succ]
    cases j with
    | zero => rw [get,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [get_succ,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt h0,zero_add]
      exact ih (f:=fun i => f (i+1)) (fun i hi => hf _ (by omega)) (by omega)

theorem digits_get (hb : 0 < B) {A : ℕ} (ha : A < B^N) :
    digits B N (fun i => get B i A) = A := by
  induction N generalizing A with
  | zero =>
    rw [pow_zero] at ha
    simp [digits,show A=0 by omega]
  | succ k ih =>
    rw [digits_succ]
    simp_rw [get_succ]
    rw [ih ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [pow_succ] at ha)),get,
      pow_zero,Nat.div_one,Nat.mod_add_div]

theorem digits_bound {f : ℕ → ℕ} (_hb : 0 < B) (hf : ∀ i < N, f i < B) :
    digits B N f < B^N := by
  induction N generalizing f with
  | zero => simp [digits]
  | succ k ih =>
    have h := ih (f:=fun i => f (i+1)) (fun i hi => hf _ (by omega))
    have h' := Nat.mul_le_mul_left B (show digits B k (fun i => f (i+1))+1 ≤ B^k from h)
    rw [digits_succ,pow_succ']
    rw [mul_add,mul_one] at h'
    have h0 := hf 0 (by omega)
    omega

theorem get_and (w i A C : ℕ) :
    get (2^w) i (A &&& C) = get (2^w) i A &&& get (2^w) i C := by
  simp only [get,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]

#print axioms rep_sum
#print axioms total_eq
#print axioms get_digits
#print axioms digits_get
#print axioms digits_bound
#print axioms get_and
end Sharpness.Packing.Li.Pack
