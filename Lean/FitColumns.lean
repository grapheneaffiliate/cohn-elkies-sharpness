import FitReal

/-! Linear reconstruction from a fixed orthonormal frame. -/
set_option autoImplicit false
set_option maxHeartbeats 120000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

def basis (d : ℕ) : OrthonormalBasis (Fin d) ℝ (Space d) := EuclideanSpace.basisFun _ _

theorem basis_unit (i : Fin d) : ‖basis d i‖ = 1 := (basis d).orthonormal.1 i

theorem basis_sum (x : Space d) : ∑ i, ⟪basis d i,x⟫ • basis d i = x := by
  simp_rw [← OrthonormalBasis.repr_apply_apply]
  exact (basis d).sum_repr _

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def columns (u : Fin d → H) : Space d →L[ℝ] H :=
  ((basis d).toBasis.constr ℝ u).toContinuousLinearMap

theorem columns_apply (u : Fin d → H) (x : Space d) :
    columns u x = ∑ j, ⟪basis d j,x⟫ • u j := by
  change ((basis d).toBasis.constr ℝ u) x = _
  rw [Module.Basis.constr_apply_fintype]
  apply sum_congr rfl
  intro j _
  rw [← OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis_repr]
  rfl

theorem columns_norm (u : Fin d → H) : ‖columns u‖ ≤ ∑ i, ‖u i‖ := by
  refine (columns u).opNorm_le_bound (sum_nonneg (fun _ _ => norm_nonneg _)) ?_
  intro x
  rw [columns_apply,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  have h := abs_real_inner_le_norm (basis d i) x
  rw [basis_unit,one_mul] at h
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem columns_sq (u : Fin d → H) : ‖columns u‖^2 ≤ d * ∑ i, ‖u i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (columns_norm u) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d)) (fun _ => (1:ℝ)) (fun i => ‖u i‖)

#print axioms columns_sq
end Sharpness.Packing.Rigid
