import Sharpness.Discriminant
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# Exact Ramanujan identities in every degree

Transfer the three complex derivative identities to the divisor-sum
series of JetRows. The derivative argument is local at q = 0.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Sharpness.JetRank

open UpperHalfPlane Filter Complex ModularForm Derivative EisensteinSeries
open scoped Manifold MatrixGroups Topology Real ArithmeticFunction.sigma

private theorem euler_iter (n : ℕ) (F : ℂ → ℂ) (h : AnalyticAt ℂ F 0) :
    iteratedDeriv n (fun q => q * deriv F q) 0 = n * iteratedDeriv n F 0 := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have e : deriv (fun q => q * deriv F q) =ᶠ[𝓝 0]
        (fun q => deriv F q + q * deriv (deriv F) q) := by
      filter_upwards [h.eventually_analyticAt] with q hq
      simpa using! ((hasDerivAt_id' q).mul hq.deriv.differentiableAt.hasDerivAt).deriv
    have hmul : AnalyticAt ℂ (fun q => q * deriv (deriv F) q) 0 :=
      analyticAt_id.mul h.deriv.deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', e.iteratedDeriv_eq n,
      iteratedDeriv_fun_add h.deriv.contDiffAt hmul.contDiffAt, ih _ h.deriv]
    push_cast
    ring

private theorem change_q (f : ℍ → ℂ)
    (hp : Function.Periodic (f ∘ ofComplex) ((1:ℝ) : ℂ))
    (ha : AnalyticAt ℂ (cuspFunction 1 f) 0) :
    cuspFunction 1 (normalizedDerivOfComplex f) =ᶠ[𝓝 0]
      fun q => q * deriv (cuspFunction 1 f) q := by
  have a : cuspFunction 1 (normalizedDerivOfComplex f) =ᶠ[𝓝[≠] 0]
      fun q => q * deriv (cuspFunction 1 f) q := by
    filter_upwards [self_mem_nhdsWithin, ha.eventually_analyticAt.filter_mono
        (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0),
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with q hq hqA hm
    have hq0 : q ≠ 0 := hq
    let z := Function.Periodic.invQParam 1 q
    have hz : 0 < z.im := Function.Periodic.im_invQParam_pos_of_norm_lt_one
      one_pos (mem_ball_zero_iff.mp hm) hq0
    have hy : Function.Periodic.qParam 1 z = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    have hd : HasDerivAt (Function.Periodic.qParam 1) (q * (2 * π * I)) z := by
      rw [← hy]
      unfold Function.Periodic.qParam
      simpa using
        ((hasDerivAt_id' z).const_mul (2 * π * I)).cexp
    have hd' : DifferentiableAt ℂ (cuspFunction 1 f) (Function.Periodic.qParam 1 z) :=
      hy.symm ▸ hqA.differentiableAt
    have e : cuspFunction 1 f ∘ Function.Periodic.qParam 1 = f ∘ ofComplex :=
      funext fun w => Function.Periodic.eq_cuspFunction one_ne_zero hp w
    have hh := (hd'.hasDerivAt.comp z hd).deriv
    rw [e, hy] at hh
    rw [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
      Function.comp_apply, ofComplex_apply_of_im_pos hz, normalizedDerivOfComplex]
    change (2 * π * I)⁻¹ * deriv (f ∘ ofComplex) z = _
    rw [hh]
    field_simp
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE a
  rw [cuspFunction, Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
  have H : ContinuousAt (fun q => q * deriv (cuspFunction 1 f) q) 0 :=
    continuousAt_id.mul ha.deriv.continuousAt
  exact ((H.continuousWithinAt (s := {0}ᶜ)).congr' a.symm).limUnder_eq

theorem normalizedDeriv_coeff (f : ℍ → ℂ) (n : ℕ)
    (hp : Function.Periodic (f ∘ ofComplex) ((1:ℝ) : ℂ))
    (ha : AnalyticAt ℂ (cuspFunction 1 f) 0) :
    (qExpansion 1 (normalizedDerivOfComplex f)).coeff n =
      n * (qExpansion 1 f).coeff n := by
  rw [qExpansion_coeff, qExpansion_coeff, (change_q f hp ha).iteratedDeriv_eq n,
    euler_iter n _ ha]
  ring

open Finset
private theorem e_coeff (p : ℕ) (a : ℤ) (n : ℕ) :
    (eisenstein p a n : ℂ) =
      if n = 0 then 1 else (a:ℂ) * ↑(ArithmeticFunction.sigma p n) := by
  cases n with
  | zero => simp [eisenstein]
  | succ n =>
    have hv : (n+1).divisors = (range (n+2)).filter (fun d => 0 < d ∧ (n+1) % d = 0) := by
      ext d
      rw [Nat.mem_divisors, mem_filter, mem_range, ← Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨hd,_⟩
        exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd),
          Nat.pos_of_dvd_of_pos hd (by omega), hd⟩
      · exact fun h => ⟨h.2.2,by omega⟩
    rw [eisenstein, range_sum, ArithmeticFunction.sigma_apply, hv, sum_filter]
    simp

private theorem a2 : AnalyticAt ℂ (cuspFunction 1 E2) 0 :=
  analyticAt_cuspFunction_zero one_pos (by simpa using E2_periodic)
    E2_mdifferentiable isBoundedAtImInfty_E2

private theorem c2 (n : ℕ) : (qExpansion 1 E2).coeff n = (e2 n : ℂ) := by
  rw [e2, e_coeff]
  push_cast
  exact (qExpansion_coeff_unique (c := fun m => if m=0 then 1 else
      (-24:ℂ) * ↑(ArithmeticFunction.sigma 1 m)) one_pos a2 (fun z => by
    simpa [Function.Periodic.qParam] using hasSum_qExpansion_E2 z) n).symm

private theorem c4 (n : ℕ) : (qExpansion 1 E₄).coeff n = (e4 n : ℂ) := by
  rw [e4, e_coeff, E_qExpansion_coeff _ ⟨2,rfl⟩]
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

private theorem c6 (n : ℕ) : (qExpansion 1 E₆).coeff n = (e6 n : ℂ) := by
  rw [e6, e_coeff, E_qExpansion_coeff _ ⟨3,rfl⟩]
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]

private theorem qproduct {F G : PowerSeries ℂ} {f g : Series}
    (hF : ∀ n, F.coeff n = (f n : ℂ)) (hG : ∀ n, G.coeff n = (g n : ℂ)) (n : ℕ) :
    (F*G).coeff n = (mul f g n : ℂ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul, range_sum]
  simp [hF,hG]

private theorem a4 : AnalyticAt ℂ (cuspFunction 1 E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL

private theorem a6 : AnalyticAt ℂ (cuspFunction 1 E₆) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL

private theorem aProd {F G : ℍ → ℂ} (h : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (g : AnalyticAt ℂ (cuspFunction 1 G) 0) : AnalyticAt ℂ (cuspFunction 1 (F*G)) 0 := by
  rw [cuspFunction_mul h.continuousAt g.continuousAt]
  exact h.mul g

private theorem aSub {F G : ℍ → ℂ} (h : AnalyticAt ℂ (cuspFunction 1 F) 0)
    (g : AnalyticAt ℂ (cuspFunction 1 G) 0) : AnalyticAt ℂ (cuspFunction 1 (F-G)) 0 := by
  rw [cuspFunction_sub h.continuousAt g.continuousAt]
  exact h.sub g

theorem ramAll (n : ℕ) :
    12 * (n : ℤ) * e2 n = mul e2 e2 n - e4 n ∧
    3 * (n : ℤ) * e4 n = mul e2 e4 n - e6 n ∧
    2 * (n : ℤ) * e6 n = mul e2 e6 n - mul e4 e4 n := by
  refine ⟨?_,?_,?_⟩
  · have h := normalizedDeriv_coeff E2 n (by simpa using E2_periodic) a2
    rw [normalizedDerivOfComplex_E₂, pow_two, qExpansion_smul (aSub (aProd a2 a2) a4),
      qExpansion_sub (aProd a2 a2) a4, qExpansion_mul a2 a2,
      PowerSeries.coeff_smul, map_sub, qproduct c2 c2, c4, c2, smul_eq_mul] at h
    apply Int.cast_injective (α := ℂ)
    push_cast
    linear_combination -12 * h
  · have h := normalizedDeriv_coeff E₄ n
      (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL) a4
    rw [normalizedDerivOfComplex_E₄, qExpansion_smul (aSub (aProd a2 a4) a6),
      qExpansion_sub (aProd a2 a4) a6, qExpansion_mul a2 a4,
      PowerSeries.coeff_smul, map_sub, qproduct c2 c4, c6, c4, smul_eq_mul] at h
    apply Int.cast_injective (α := ℂ)
    push_cast
    linear_combination -3 * h
  · have h := normalizedDeriv_coeff E₆ n
      (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL) a6
    rw [normalizedDerivOfComplex_E₆, pow_two, qExpansion_smul (aSub (aProd a2 a6) (aProd a4 a4)),
      qExpansion_sub (aProd a2 a6) (aProd a4 a4), qExpansion_mul a2 a6, qExpansion_mul a4 a4,
      PowerSeries.coeff_smul, map_sub, qproduct c2 c6, qproduct c4 c4, c6, smul_eq_mul] at h
    apply Int.cast_injective (α := ℂ)
    push_cast
    linear_combination -2 * h

#print axioms normalizedDeriv_coeff
#print axioms ramAll

end Sharpness.JetRank
