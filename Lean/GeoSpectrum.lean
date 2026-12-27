import GeoCompress
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! An explicit bound on the smaller determinant of two opposite strains. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Strain
variable {L T δ : ℝ} {c y z : Space d}

abbrev Op (d : ℕ) := Space d →L[ℝ] Space d
variable {S : Op d} {t : ℝ}

def perturb (S : Op d) (t : ℝ) : Space d →ₗ[ℝ] Space d :=
  LinearMap.id + t • S.toLinearMap

theorem det_eq (hs : S.toLinearMap.IsSymmetric) (t : ℝ) :
    LinearMap.det (perturb S t) =
      ∏ i, (1 + t * hs.eigenvalues rfl i) := by
  unfold perturb
  rw [← LinearMap.det_toMatrix (hs.eigenvectorBasis rfl).toBasis,map_add,map_smul,
    LinearMap.toMatrix_id,hs.toMatrix_eigenvectorBasis rfl,← Matrix.diagonal_smul,
    ← Matrix.diagonal_one,Matrix.diagonal_add,Matrix.det_diagonal]
  simp

theorem eig_le (hs : S.toLinearMap.IsSymmetric) (hn : ‖S‖ = 1)
    (i : Fin (Module.finrank ℝ (Space d))) : |hs.eigenvalues rfl i| ≤ 1 := by
  have h := S.le_opNorm (hs.eigenvectorBasis rfl i)
  have e : S (hs.eigenvectorBasis rfl i) =
      hs.eigenvalues rfl i • hs.eigenvectorBasis rfl i := hs.apply_eigenvectorBasis rfl _
  rw [e,hn,norm_smul,Real.norm_eq_abs,(hs.eigenvectorBasis rfl).orthonormal.1 i,
    mul_one,one_mul] at h
  exact h

theorem eig_big (hs : S.toLinearMap.IsSymmetric) (hn : ‖S‖ = 1) :
    ∃ i, 1/2 ≤ |hs.eigenvalues rfl i| := by
  by_contra! h
  have hle : ‖S‖ ≤ 1/2 := by
    apply S.opNorm_le_bound (by norm_num)
    intro x
    have hp : ‖S x‖^2 ≤ ((1/2)*‖x‖)^2 := by
      let e := hs.eigenvectorBasis rfl
      rw [mul_pow,← e.sum_sq_norm_inner_right (S x), ← e.sum_sq_norm_inner_right x,
        Finset.mul_sum]
      apply sum_le_sum
      intro i _
      have hi : ⟪e i,S x⟫ = hs.eigenvalues rfl i * ⟪e i,x⟫ := by
        rw [← real_inner_smul_left,show hs.eigenvalues rfl i • e i = S (e i) from
          (hs.apply_eigenvectorBasis rfl i).symm]
        exact (hs (e i) x).symm
      rw [hi,norm_mul,mul_pow,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i).le 2)
        (sq_nonneg _)
    exact le_of_sq_le_sq hp (by positivity)
  linarith

#print axioms det_eq
#print axioms eig_big
end Strain
end Sharpness.Packing
