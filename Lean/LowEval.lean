import LowAction

/-! Expanding the tensor contraction as a product of matrix entries. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Sharpness.Packing.Li.Pack
open Finset Function
variable {n d : ℕ}

def switches (j : Fin d) : Equiv.Perm (Grid n d × Fin n) where
  toFun s := (update s.1 j s.2,s.1 j)
  invFun s := (update s.1 j s.2,s.1 j)
  left_inv := by intro s; simp
  right_inv := by intro s; simp

theorem adjoint (j : Fin d) (M : ℕ → ℕ → ℤ) (f g : Grid n d → ℤ) :
    ∑ x, action j M f x * g x =
    ∑ x, f x * ∑ a : Fin n, M a (x j) * g (update x j a) := by
  simp only [action,sum_mul,mul_sum]
  rw [← Fintype.sum_prod_type' (fun (x : Grid n d) (a : Fin n) => M (x j) a * f (update x j a) * g x),
    ← Fintype.sum_prod_type' (fun (x : Grid n d) (a : Fin n) => f x * (M a (x j) * g (update x j a)))]
  rw [← Equiv.sum_comp (switches (n:=n) j) (fun s => f s.1 *
    (M s.2 (s.1 j) * g (update s.1 j s.2)))]
  apply sum_congr rfl
  rintro ⟨x,a⟩ _
  simp [switches]
  ring

def col (i : ℕ) (M : ℕ → ℕ → ℤ) (k x : Grid n d) (j : Fin d) : ℤ :=
  if j.val < i then if k j = x j then 1 else 0 else M (k j) (x j)

def query (i : ℕ) (M : ℕ → ℕ → ℤ) (k x : Grid n d) : ℤ := ∏ j, col i M k x j

theorem shift (j : Fin d) (M : ℕ → ℕ → ℤ) (k x : Grid n d) :
    (∑ a : Fin n, M a (x j) * query (j.val+1) M k (update x j a)) = query j.val M k x := by
  have h (a : Fin n) : query (j.val+1) M k (update x j a) =
      (if k j = a then 1 else 0) * ∏ i ∈ univ.erase j, col j.val M k x i := by
    rw [query,← mul_prod_erase _ _ (mem_univ j)]
    congr 1
    · simp [col]
    · refine prod_congr rfl (fun i hi => ?_)
      have he := (mem_erase.mp hi).1
      have hne : i.val ≠ j.val := fun hh => he (Fin.ext hh)
      simp only [col,update_of_ne he,show i.val < j.val+1 ↔ i.val < j.val by omega]
  simp_rw [h]
  rw [sum_eq_single (k j)]
  · rw [query,← mul_prod_erase _ _ (mem_univ j)]
    simp [col]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem transform_sum (M : ℕ → ℕ → ℤ) (f : Grid n d → ℤ) (k : Grid n d) :
    iter M f d k = ∑ x, f x * ∏ j, M (k j) (x j) := by
  have h (i : ℕ) (hi : i ≤ d) :
      ∑ x, iter M f i x * query i M k x = ∑ x, f x * ∏ j, M (k j) (x j) := by
    induction i with
    | zero => simp [iter,query,col]
    | succ i ih =>
      rw [iter,dite_eq_left (show i < d by omega),adjoint]
      simpa only [shift ⟨i,hi⟩ M k] using ih (by omega)
  rw [← h d le_rfl,sum_eq_single k]
  · simp [query,col]
  · intro x _ hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ j) (by simp [col,Ne.symm hj])
  · simp

#print axioms adjoint
#print axioms shift
#print axioms transform_sum
end Sharpness.Packing.Li.Pack
