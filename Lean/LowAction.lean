import LowLine
import Mathlib.Algebra.Order.Ring.Abs

/-! The integer recursion acts on every entry as the one-dimensional matrix. -/
namespace Sharpness.Packing.Li.Pack
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Finset Function
variable {n d w W D : ℕ} [NeZero n]
variable {M : ℕ → ℕ → ℤ} {f : Grid n d → ℤ}

def action (j : Fin d) (M : ℕ → ℕ → ℤ) (f : Grid n d → ℤ) (x : Grid n d) : ℤ :=
  ∑ i : Fin n, M (x j) i * f (update x j i)

def iter (M : ℕ → ℕ → ℤ) (f : Grid n d → ℤ) : ℕ → Grid n d → ℤ
  | 0 => f
  | i+1 => if hi : i < d then action ⟨i,hi⟩ M (iter M f i) else 0

theorem fiber_action (w : ℕ) (j : Fin d) (M : ℕ → ℕ → ℤ) (f : Grid n d → ℤ) (a : Fin n) :
    fiber w j a (action j M f) = ∑ i : Fin n, fiber w j i f * M a i := by
  simp only [fiber,action,update_self,update_idem,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  ring

theorem step_eq (hw : 0 < w) (j : Fin d) (M : ℕ → ℕ → ℤ)
    (hf : ∀ x, 0 ≤ f x + half w ∧ f x + half w < (2^w:ℕ)) :
    step w n d j.val M (ipack w f) = ipack w (action j M f) := by
  rw [step,total_eq,pack_fibers w j (action j M f)]
  simp_rw [extract_line hw f (half w) hf j,spread,total_eq,mul_sum,fiber_action,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem split_base (hw : 0 < w) : 2^w = 2*half w := by
  unfold half
  conv_lhs => rw [show w = w-1+1 by omega,pow_succ']

def bounded (n D : ℕ) (M : ℕ → ℕ → ℤ) :=
  ∀ a b : Fin n, |M a b| ≤ D

omit [NeZero n] in
theorem iter_bound (hm : bounded n D M) (hf : ∀ x, |f x| ≤ W) {i : ℕ} (hi : i ≤ d)
    (x : Grid n d) : |iter M f i x| ≤ (↑(W*(n*D)^i) : ℤ) := by
  induction i generalizing x with
  | zero => simpa [iter] using hf x
  | succ i ih =>
    rw [iter,dite_eq_left (show i < d by omega),action]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, (D:ℤ) * ↑(W*(n*D)^i) := by
          refine sum_le_sum fun a _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hm _ _) (ih (by omega) _) (abs_nonneg _) (by positivity)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];push_cast;ring

theorem fold_eq (hw : 0 < w) (hd : 0 < D) (hm : bounded n D M)
    (hc : W * (n*D)^d < half w) (hf : ∀ x, |f x| ≤ W)
    {A : ℕ} (ha : (A:ℤ) = ipack w f) {i : ℕ} (hi : i ≤ d) :
    fold w n d M A i = ipack w (iter M f i) := by
  have hn := NeZero.pos n
  induction i with
  | zero => exact ha
  | succ i ih =>
    rw [fold,ih (by omega),iter,dite_eq_left (show i < d by omega)]
    refine step_eq hw ⟨i,by omega⟩ M ?_
    intro x
    have h := abs_le.mp (iter_bound hm hf (show i ≤ d by omega) x)
    have hv : W*(n*D)^i < half w := lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by omega))) hc
    have he := split_base hw
    omega

#print axioms step_eq
#print axioms iter_bound
#print axioms fold_eq
end Sharpness.Packing.Li.Pack
