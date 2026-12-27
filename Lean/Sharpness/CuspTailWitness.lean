import Sharpness.CuspTailExp

/-! A nonzero normalized exponential with maximum at y=3. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Sharpness.Cusp.Example
open scoped Real

def g (j : ℕ) : ℝ := if j = 1 then 1 else 0
def M : ℝ := (3/(2*π*Real.exp 1))^3
def P (j : ℕ) : ℝ := (j:ℝ)^5 + g j

theorem nonzero : 0 < M := by unfold M; positivity

theorem bound : CoeffBound 3 g M := by
  intro n _
  by_cases h : n = 1
  · subst n
    norm_num [g,M,← mul_pow]
  · rw [g,ite_eq_right h,abs_zero]
    unfold M
    positivity

theorem approach : Approach 3 g M := by
  intro ε hε
  refine ⟨3,le_rfl,?_⟩
  rw [tsum_eq_single 1 (fun j hj => by simp [term,g,hj])]
  have ht := term_at_optimal (g := g) (h:=3) (n:=1) (by decide)
  norm_num [g] at ht
  change M - ε ≤ term 3 g 3 1
  apply (sub_le_self M hε.le).trans_eq
  exact ht.symm

theorem finite_sum : firstSum 3 g = 1 := by
  rw [firstSum,Finset.sum_eq_single 1]
  · simp [g]
  · intro j _ hj
    simp [g,hj]
  · simp

theorem check : 4 * firstSum 3 g < 1 * ((3:ℝ)+1)^(3-1:ℕ) := by
  rw [finite_sum]
  norm_num

theorem rejects_equality : ¬ (4 * firstSum 3 g < (1/4) * ((3:ℝ)+1)^(3-1:ℕ)) := by
  rw [finite_sum]
  norm_num

theorem example_tail {n : ℕ} (hn : 3 < n) : (1:ℝ)/2 * (n:ℝ)^5 ≤ P n :=
  tail_of_approach (P:=P) (h:=3) (c:=1) (by decide) nonzero.le bound (by simp [g])
    approach one_pos (by exact check) hn (by simp [P])

#print axioms nonzero
#print axioms bound
#print axioms approach
#print axioms check
#print axioms rejects_equality
#print axioms example_tail
end Sharpness.Cusp.Example
