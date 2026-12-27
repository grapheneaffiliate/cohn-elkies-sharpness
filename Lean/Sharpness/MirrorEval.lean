import Sharpness.MirrorRows
import Sharpness.LargeProduct

/-! Soundness of coefficient comparison on the whole nonnegative real axis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Sharpness.Mellin.Mirror
open Finset

def value (t : ℝ) : List ℕ → ℝ
  | [] => 0
  | x::s => x + t * value t s

theorem ordered_value {l r : List ℕ} {t : ℝ} (ht : 0 ≤ t)
    (h : ordered l r = true) : value t l ≤ value t r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [ordered, value]
  | cons x s ih =>
    cases r with
    | nil => simp [ordered] at h
    | cons y u =>
      simp only [ordered, Bool.and_eq_true,decide_eq_true_eq] at h
      exact add_le_add (Nat.cast_le.mpr h.1) (mul_le_mul_of_nonneg_left (ih h.2) ht)

theorem value_push (t : ℝ) (a b : ℕ) (l : List ℕ) (r : ℕ) :
    value t (push a b l r) = (a + b*t) * value t l + r := by
  induction l generalizing r with
  | nil => simp [push,value]
  | cons x s ih =>
    simp only [push, value, ih, Nat.cast_add, Nat.cast_mul]
    ring

theorem value_finish (t : ℝ) (a b : ℕ) (l : List ℕ) (u : ℕ) :
    value t (finish a b l u) = (a + b*t)^u * value t l := by
  induction u with
  | zero => simp [finish]
  | succ u ih => rw [finish,value_push,ih,pow_succ];push_cast;ring

def piece (l : Bool) (x t : ℝ) : ℝ :=
  if l then (x+1)^2*(x^2+t) else x^2*((x+1)^2+t)

def block (l : Bool) (x t : ℝ) := piece l (1/2+x) t * piece l (5/2+x) t

def blocks (k : ℕ) (l : Bool) (t : ℝ) :=
  ∏ j ∈ range k, block l ((j:ℝ)/k) t

theorem value_layer {h : ℕ} (hh : 0 < h) (i j : ℕ) (l : Bool) (s : List ℕ) (t : ℝ) :
    value t (layer h i j l s) =
      (2*(h:ℝ))^4 * piece l (i/2+(j:ℝ)/h) t * value t s := by
  have hp : (h:ℝ) ≠ 0 := by positivity
  cases l <;> simp [layer,value_push,piece] <;> left <;> field_simp <;> ring

theorem value_assemble {h : ℕ} (hh : 0 < h) (l : Bool) (n : ℕ) (t : ℝ) :
    value t (assemble h l n) =
      ((2*(h:ℝ))^8)^n * ∏ j ∈ range n, block l ((j:ℝ)/h) t := by
  induction n with
  | zero => simp [assemble,value]
  | succ n ih =>
    rw [assemble,value_layer hh,value_layer hh,ih,pow_succ,prod_range_succ,block]
    push_cast
    ring

def Shape (k : ℕ) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (1+C*t)^10 * blocks k false t ≤ (1+t/74)^10 * blocks k true t

theorem shape_of_check {h p q : ℕ} (hh : 0 < h) (hq : 0 < q)
    (hc : checkShape h p q = true) : Shape h ((p:ℝ)/q) := by
  intro t ht
  have r := ordered_value ht hc
  rw [value_finish,value_finish,value_assemble hh,value_assemble hh] at r
  push_cast at r
  have e : (74*(q:ℝ)+74*p*t) = (1+(p:ℝ)/q*t)*(74*q) := by field_simp
  have f : (74*(q:ℝ)+q*t) = (1+t/74)*(74*q) := by ring
  rw [e,f,mul_pow,mul_pow (1+t/74)] at r
  apply (mul_le_mul_iff_right₀
    (show (0:ℝ) < (74*(q:ℝ))^10 * ((2*(h:ℝ))^8)^h by positivity)).mp
  unfold blocks
  linarith only [r]

#print axioms shape_of_check
end Sharpness.Mellin.Mirror
