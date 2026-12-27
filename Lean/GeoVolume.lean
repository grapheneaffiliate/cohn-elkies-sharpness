import GeoSpectrum

/-! A quantitative volume contraction, uniform in the self-adjoint operator. -/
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

theorem det_product (hs : S.toLinearMap.IsSymmetric) (hn : ‖S‖ = 1)
    (ht : 0 < t) (ht' : t ≤ 1/2) :
    |LinearMap.det (perturb S t)| * |LinearMap.det (perturb S (-t))| ≤
      1-(t/2)^2 := by
  let F (i : Fin (Module.finrank ℝ (Space d))) := |1 - (t * hs.eigenvalues rfl i)^2|
  have he (i) : F i = 1 - (t * hs.eigenvalues rfl i)^2 := by
    unfold F
    have hl : |t * hs.eigenvalues rfl i| ≤ 1 := by
      rw [abs_mul,abs_of_pos ht]
      exact (mul_le_of_le_one_right ht.le (eig_le hs hn i)).trans (by linarith)
    exact abs_of_nonneg (sub_nonneg.mpr (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hl 2))
  have hu (i) : F i ≤ 1 := by rw [he]; exact sub_le_self _ (sq_nonneg _)
  obtain ⟨j,hj⟩ := eig_big hs hn
  have hj' : F j ≤ 1-(t/2)^2 := by
    rw [he]
    apply sub_le_sub_left
    rw [← sq_abs (t * _),abs_mul,abs_of_pos ht]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  rw [← abs_mul,det_eq hs,det_eq hs,← prod_mul_distrib,abs_prod]
  calc
    _ = ∏ i, F i := by
      apply prod_congr rfl
      intro i _
      unfold F
      congr 1
      ring
    _ ≤ F j := by
      rw [← mul_prod_erase _ F (mem_univ j)]
      apply mul_le_of_le_one_right (abs_nonneg _)
      have hprod (J : Finset (Fin (Module.finrank ℝ (Space d)))) :
          ∏ i ∈ J, F i ≤ ∏ _i ∈ J, (1:ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hu i)
      simpa using hprod (univ.erase j)
    _ ≤ _ := hj'

theorem det_choice (hs : S.toLinearMap.IsSymmetric) (hn : ‖S‖ = 1)
    (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ u : ℝ, |u| = t ∧ |LinearMap.det (perturb S u)| ≤ 1-(t/2)^2/2 := by
  have h := det_product hs hn ht ht'
  by_cases h₁ : |LinearMap.det (perturb S t)| ≤ 1-(t/2)^2/2
  · exact ⟨t,abs_of_pos ht,h₁⟩
  refine ⟨-t,by rw [abs_neg,abs_of_pos ht],?_⟩
  by_contra! h₂
  have hl : 0 ≤ 1-(t/2)^2/2 := by nlinarith
  have h₃ := mul_lt_mul (lt_of_not_ge h₁) h₂.le (show 0 < 1-(t/2)^2/2 by nlinarith) (abs_nonneg _)
  nlinarith only [h,h₃,sq_nonneg ((t/2)^2/2)]

#print axioms det_choice
end Strain
end Sharpness.Packing
