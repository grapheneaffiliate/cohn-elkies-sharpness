import Sharpness.MinWeight
import Sharpness.MinBasis

/-! No level-one form of positive weight 4m with constant term one has
a gap through index floor(m/3)+1. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Sharpness.Minimum
open PowerSeries UpperHalfPlane ModularForm Derivative EisensteinSeries
open scoped MatrixGroups ComplexOrder ArithmeticFunction.sigma
local notation "P" => PowerSeries ℂ
local notation "A" => qExpansion 1 discriminant
local notation "F" => qExpansion 1 E₄
local notation "E" => qExpansion 1 E2

private theorem a2 : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
  analyticAt_cuspFunction_zero one_pos (by simpa using E2_periodic)
    E2_mdifferentiable isBoundedAtImInfty_E2

theorem e2_coeff (n : ℕ) : coeff n E = if n=0 then 1 else
    (-24:ℂ) * ↑(ArithmeticFunction.sigma 1 n) := by
  exact (qExpansion_coeff_unique (c := fun m => if m=0 then 1 else
      (-24:ℂ) * ↑(ArithmeticFunction.sigma 1 m)) one_pos a2 (fun z => by
    simpa [Function.Periodic.qParam] using hasSum_qExpansion_E2 z) n).symm

theorem e4_coeff (n : ℕ) : coeff n F = if n=0 then 1 else
    (240:ℂ) * ↑(ArithmeticFunction.sigma 3 n) := by
  rw [E_qExpansion_coeff _ ⟨2,rfl⟩]
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

theorem q_deriv_disc : eul A = E * A := by
  have ha : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  have hp : Function.Periodic (discriminant ∘ ofComplex) ((1:ℝ) : ℂ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL
  ext n
  rw [eul_coeff,← JetRank.normalizedDeriv_coeff _ _ hp ha,
    normalizedDerivOfComplex_discriminant,qExpansion_mul a2 ha]

theorem inverse_data : ∃ V : P, A*V = X ∧ eul V = (1-E)*V ∧ constantCoeff V = 1 := by
  have h0 : constantCoeff A = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simpa using CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr h0
  have hu : constantCoeff U = 1 := by
    have hj := discriminant_qExpansion_coeff_one
    rw [hU] at hj
    rw [← coeff_zero_eq_constantCoeff,← coeff_succ_X_mul]
    exact hj
  have hav : A*U⁻¹ = X := by
    rw [hU,mul_assoc,PowerSeries.mul_inv_cancel U (by rw [hu];exact one_ne_zero),mul_one]
  refine ⟨U⁻¹,hav,?_,by rw [constantCoeff_inv,hu,inv_one]⟩
  have hd := congrArg eul hav
  rw [eul_mul,q_deriv_disc,show eul (X:P) = X by simp [eul]] at hd
  have hn : A ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at hav
    exact X_ne_zero hav.symm
  apply mul_left_cancel₀ hn
  linear_combination hd - hav

theorem no_modular_gap {m : ℕ} (hm : 0 < m) (g : ModularForm 𝒮ℒ ((4*m:ℕ):ℤ))
    (h0 : coeff 0 (qExpansion 1 g) = 1)
    (hgap : ∀ n : ℕ, 0 < n → n ≤ m/3+1 → coeff n (qExpansion 1 g) = 0) : False := by
  obtain ⟨V,hv,he,hu⟩ := inverse_data
  have nE : NN (1-E) := by
    intro n
    rw [map_sub,coeff_one,e2_coeff]
    split
    · simp
    · rw [zero_sub,← neg_mul,neg_neg]
      exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hF : ∀ n : ℕ, 0 < coeff n F := by
    intro n
    rw [e4_coeff]
    split
    · exact one_pos
    · rename_i hn
      exact mul_pos (by norm_num) (by exact_mod_cast ArithmeticFunction.sigma_pos 3 n hn)
  exact no_gap q_deriv_disc hv he hu nE
    (by rw [← coeff_zero_eq_constantCoeff,e2_coeff];simp) hF
    (by rw [← coeff_zero_eq_constantCoeff,e4_coeff];simp) hm
    (JetRank.minBasis_span m g) h0 hgap

#print axioms q_deriv_disc
#print axioms inverse_data
#print axioms no_modular_gap
end Sharpness.Minimum
