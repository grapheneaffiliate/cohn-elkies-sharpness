import Sharpness.CEFinal
import Sharpness.CEExamples

/-! Concrete configurations and an obstruction to a universal grid statement. -/
set_option autoImplicit false
open Metric
namespace Sharpness.Packing

theorem off_grid_maximizer (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    ∃ U : Set (Space d), Separated r U ∧ upper U = density d r ∧ ¬ SquaredGrid 2 U := by
  obtain ⟨n,hn⟩ := exists_nat_gt (r^2)
  let a : ℝ := Real.sqrt (2*n+1)
  have ha : a^2 = 2*n+1 := Real.sq_sqrt (by positivity)
  have hpos : 0 ≤ a := Real.sqrt_nonneg _
  have hlt : r < a := by nlinarith
  let x : Space d := a • EuclideanSpace.basisFun (Fin d) ℝ ⟨0,hd⟩
  have hx : ‖x‖ = a := by simp [x,norm_smul,Real.norm_of_nonneg hpos]
  have hs : Separated r ({0,x} : Set (Space d)) := by
    intro u hu v hv ne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact (ne rfl).elim
    · simpa [hx] using hlt.le
    · simpa [hx] using hlt.le
    · exact (ne rfl).elim
  obtain ⟨U,hU,hsep,he⟩ := density_attained_extending hd hr hs ((Set.finite_singleton x).insert 0).isBounded
  refine ⟨U,hsep,he,?_⟩
  intro hg
  have hne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hr.trans hlt)
  obtain ⟨m,hm⟩ := hg (hU (by simp : x ∈ ({0,x} : Set (Space d))))
    (hU (by simp : (0:Space d) ∈ ({0,x} : Set (Space d)))) hne
  rw [dist_zero_right,hx,ha] at hm
  have he' : 2*n+1 = 2*m := by exact_mod_cast hm
  omega

theorem two_point_patch : ApproxPatch 8 2 1 2 := by
  let x : Space 8 := (2 : ℝ) • Example.e 0
  have hx : ‖x‖ = 2 := by norm_num [x,norm_smul]
  intro ε hε
  refine ⟨fun i => if i = 0 then 0 else x,?_,?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [hi,mem_closedBall,hx]
  · intro i j hn
    have hh : dist (if i = 0 then 0 else x) (if j = 0 then 0 else x) = 2 := by
      split <;> split <;> simp [hx] <;> omega
    refine ⟨?_,2,?_⟩ <;> rw [hh] <;> norm_num <;> linarith

theorem two_point_impossible : ¬ ApproxPatch 8 2 5 2 := by
  intro h
  obtain ⟨p,hb,hs⟩ := h (1/2) (by norm_num)
  have h₀ := mem_closedBall.mp (hb 0)
  have h₁ := mem_closedBall.mp (hb 1)
  linarith [dist_triangle_right (p 0) (p 1) 0, (hs 0 1 (by decide)).1]

#print axioms off_grid_maximizer
#print axioms two_point_patch
#print axioms two_point_impossible

end Sharpness.Packing
