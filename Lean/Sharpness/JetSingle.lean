import Sharpness.JetDual
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Prod

/-!
# Reduction to normalized monomials

A single monomial with scalar 1 is sufficient for each legal choice of
four exponents. Its shifted series is evaluated using the same convolution.
-/

set_option autoImplicit false

namespace Sharpness.JetRank

theorem scalar (d : ℤ) (x : ℤ × ℤ) : (d * x.1, d * x.2) = d • x := by
  ext <;> simp

theorem lift_zero (δ : Series) (n j : ℕ) : lift δ n (fun _ => 0) j = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => simp [lift, shift, ih]

theorem lift_add (δ : Series) (n : ℕ) (z : ℤ) (f g : Row) (j : ℕ) :
    lift δ n (fun i => f i + z • g i) j = lift δ n f j + z • lift δ n g j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases j with
    | zero => simp [lift, shift]
    | succ j =>
      simp only [lift, shift, scalar, ih, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
      rw [add_add_add_comm]
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _

theorem combine_cons (z : ℤ) (a b c : ℕ) (p : List Term) :
    combine (⟨z,a,b,c⟩ :: p) =
      (fun i => combine p i + z • combine [⟨1,a,b,c⟩] i) := by
  funext i
  simp only [combine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [add_comm]
  congr 1
  ext <;> simp [term, mul_assoc]

theorem column_nil (δ : Series) (n : ℕ) : column δ n [] = fun _ => 0 := by
  funext j
  have he : combine [] = fun _ => 0 := by funext i; simp [combine]
  simp [column, he, read, lift_zero]

theorem column_cons (δ : Series) (n : ℕ) (z : ℤ) (a b c : ℕ) (p : List Term) :
    column δ n (⟨z,a,b,c⟩ :: p) =
      fun j => column δ n p j + (z:ℂ) * column δ n [⟨1,a,b,c⟩] j := by
  funext j
  unfold column
  rw [combine_cons z a b c p]
  unfold read
  split <;> simp [lift_add]

def Single (δ : Series) (k l : ℕ) (P H : Vector) : Prop :=
  ∀ n a b c : ℕ, a ≤ 2 → 12*n + 2*a + 4*b + 6*c = k+2 →
    pairing l P H (column δ n [⟨1,a,b,c⟩]) = 0

theorem from_single (δ : Series) (k l : ℕ) (P H : Vector)
    (h : Single δ k l P H) : Equations δ k l P H := by
  intro n p
  induction p with
  | nil =>
    intro
    rw [column_nil]
    simp [pairing]
  | cons u p ih =>
    rcases u with ⟨z, a, b, c⟩
    intro hv
    obtain ⟨ha, hw⟩ := hv _ List.mem_cons_self
    have hp : Valid k n p := fun u hu => hv u (List.mem_cons_of_mem _ hu)
    rw [column_cons, pairing_add, ih hp, h n a b c ha hw, mul_zero, add_zero]

#print axioms scalar
#print axioms lift_zero
#print axioms lift_add
#print axioms combine_cons
#print axioms column_nil
#print axioms column_cons
#print axioms from_single

end Sharpness.JetRank
