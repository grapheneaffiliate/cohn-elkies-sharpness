import GeoVolume

/-! Length and determinant estimates for a finite strain. -/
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

variable {S : Op d} {t : ℝ}
variable {k η u : ℝ}

def deform (S : Op d) (k u : ℝ) := k • perturb S u

theorem deform_apply (v : Space d) : deform S k u v = k • (v + u • S v) := rfl

theorem norm_deform (hn : ‖S‖ = 1) (hk : 1 < k) (v : Space d) :
    (1-|u|)*‖v‖ ≤ ‖deform S k u v‖ := by
  rw [deform_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < k)]
  apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) hk.le)
  have h := norm_sub_norm_le v (-(u • S v))
  rw [sub_neg_eq_add,norm_neg,norm_smul,Real.norm_eq_abs] at h
  have h' : ‖S v‖ ≤ ‖v‖ := by simpa [hn] using S.le_opNorm v
  linarith only [h, mul_le_mul_of_nonneg_left h' (abs_nonneg u)]

theorem deform_injective (hn : ‖S‖ = 1) (hk : 1 < k) (hu : |u| ≤ 1/2) :
    Function.Injective (deform S k u) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  have h := norm_deform (u:=u) hn hk v
  rw [hv,norm_zero] at h
  apply norm_le_zero_iff.mp
  nlinarith [norm_nonneg v]

theorem stretch (hη : r^2 ≤ k^2 * (r^2 - 2*|u| * η))
    {v : Space d} (hv : ‖v‖ = r) (hs : |⟪S v,v⟫| ≤ η) :
    r ≤ ‖deform S k u v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [deform_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,
    real_inner_smul_right,real_inner_comm (S v),hv]
  refine hη.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg k))
  have h : |u * ⟪S v,v⟫| ≤ |u| * η := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  linarith only [(abs_le.mp h).1,sq_nonneg ‖u • S v‖]

theorem deform_det (hk : 1 < k) (hdet : |LinearMap.det (perturb S u)| ≤ 1-(t/2)^2/2) :
    |LinearMap.det (deform S k u)| ≤ k^Module.finrank ℝ (Space d) * (1-(t/2)^2/2) := by
  have hk' : 0 < k := by linarith
  rw [deform,LinearMap.det_smul,abs_mul,abs_of_pos (pow_pos hk' _)]
  exact mul_le_mul_of_nonneg_left hdet (by positivity)

#print axioms stretch
#print axioms deform_det
end Strain
end Sharpness.Packing
