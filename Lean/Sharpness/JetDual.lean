import Sharpness.JetSpan
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The modular equations after reduction

Here H i stands for H(2i) in the manuscript. The proof uses the equations
only on integer test polynomials and extends them by complex linearity.
-/

set_option autoImplicit false

namespace Sharpness.JetRank

def pairing (l : ℕ) (P H y : Vector) : ℂ :=
  (∑ i ∈ Finset.range (l+1), y (2*i) * P i) +
    6 * ∑ i ∈ Finset.range l, y (2*i+1) * H i

def Equations (δ : Series) (k l : ℕ) (P H : Vector) : Prop :=
  ∀ n p, Valid k n p → pairing l P H (column δ n p) = 0

theorem pairing_add (l : ℕ) (P H y z : Vector) (c : ℂ) :
    pairing l P H (fun j => y j + c * z j) = pairing l P H y + c * pairing l P H z := by
  simp only [pairing, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem pairing_zero {δ : Series} {k l : ℕ} {P H y : Vector}
    (h : Equations δ k l P H) (hy : Realized δ k y) : pairing l P H y = 0 := by
  induction hy with
  | zero => simp [pairing]
  | step c _ hv ih => rw [pairing_add, ih, h _ _ hv, mul_zero, add_zero]

theorem annihilates {δ : Series} {k l : ℕ} {P H : Vector}
    (hf : Full δ k l) (h : Equations δ k l P H) (Q R : Vector) :
    (∑ i ∈ Finset.range (l+1), Q i * P i) +
      6 * ∑ i ∈ Finset.range l, R i * H i = 0 := by
  obtain ⟨y, hy, hv, hd⟩ := onto hf Q R
  have eq := pairing_zero h hy
  unfold pairing at eq
  have eq1 : (∑ i ∈ Finset.range (l+1), y (2*i) * P i) =
      ∑ i ∈ Finset.range (l+1), Q i * P i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hv i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have eq2 : (∑ i ∈ Finset.range l, y (2*i+1) * H i) =
      ∑ i ∈ Finset.range l, R i * H i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hd i (Finset.mem_range.mp hi)]
  rwa [eq1, eq2] at eq

theorem trivial_dual {δ : Series} {k l : ℕ} {P H : Vector}
    (hf : Full δ k l) (h : Equations δ k l P H) :
    (∀ i ≤ l, P i = 0) ∧ (∀ i < l, H i = 0) := by
  constructor
  · intro i hi
    have e := annihilates hf h (fun j => if i = j then 1 else 0) (fun _ => 0)
    simpa [ite_mul, Nat.lt_succ_of_le hi] using e
  · intro i hi
    have e := annihilates hf h (fun _ => 0) (fun j => if i = j then 1 else 0)
    simpa [ite_mul, hi] using e

theorem possible_weights (δ : Series) (k : ℕ) (P H : Vector)
    (hk : 0 < k) (hm : k%4 = 0) (h0 : H 0 = 1)
    (h : Equations δ k (k/12+1) P H) : k = 4 ∨ k = 12 := by
  by_contra! hx
  have hz := (trivial_dual (full_except δ k hk hm hx.1 hx.2) h).2 0 (by omega)
  exact one_ne_zero (h0.symm.trans hz)

theorem rootful_impossible (δ : Series) (P H : Vector)
    (h0 : H 0 = 1) : ¬ Equations δ 12 1 P H := by
  intro h
  have hz := (trivial_dual (full_rootful δ) h).2 0 (by decide)
  exact one_ne_zero (h0.symm.trans hz)

#print axioms pairing_add
#print axioms pairing_zero
#print axioms annihilates
#print axioms trivial_dual
#print axioms possible_weights
#print axioms rootful_impossible

end Sharpness.JetRank
