import Sharpness.Packing
import Mathlib.Analysis.MellinTransform

/-!
# Mellin transforms of restrictions of Schwartz functions to rays

The vanishing at the origin controls the left edge of the strip.
Every power of decay is available at infinity. The two endpoint
integrands together dominate all intermediate complex weights.
-/

set_option autoImplicit false
set_option maxHeartbeats 640000
open MeasureTheory Filter Set Asymptotics
open scoped SchwartzMap Topology
noncomputable section
namespace Sharpness.Mellin
open Packing

variable {k : ℕ} {g : 𝓢(Space (2*k), ℂ)} {e : Space (2*k)}

theorem profile_continuous (g : 𝓢(Space (2*k), ℂ)) (e : Space (2*k)) :
    Continuous (fun r : ℝ => g (r • e)) :=
  g.continuous.comp (continuous_id.smul continuous_const)

theorem profile_decay (g : 𝓢(Space (2*k), ℂ)) (he : ‖e‖ = 1) (n : ℕ) :
    (fun r : ℝ => g (r • e)) =O[atTop] (fun r : ℝ => r ^ (-(n : ℝ))) := by
  obtain ⟨C,_,hC⟩ := g.decay n 0
  simp only [norm_iteratedFDeriv_zero] at hC
  rw [isBigO_iff]
  refine ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [Real.rpow_neg hr.le,Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
    ← div_eq_mul_inv,le_div_iff₀' (by positivity)]
  simpa only [norm_smul, he, Real.norm_of_nonneg hr.le,mul_one] using hC (r • e)

theorem profile_linear_zero (e : Space (2*k)) (hg : g 0 = 0) :
    (fun r : ℝ => g (r • e)) =O[𝓝[>] 0] (fun r : ℝ => r ^ (-(-1:ℝ))) := by
  have h : DifferentiableAt ℝ (fun r : ℝ => g (r • e)) 0 :=
    g.differentiableAt.comp 0 (show DifferentiableAt ℝ (fun r : ℝ => r • e) 0 by fun_prop)
  simpa only [neg_neg,Real.rpow_one,zero_smul,hg,sub_zero] using
    h.isBigO_sub.mono (nhdsWithin_le_nhds (s := Ioi 0))

theorem profile_convergent (_hk : 0 < k) (he : ‖e‖ = 1) (hg : g 0 = 0)
    {s : ℂ} (hs : 0 ≤ s.re) :
    MellinConvergent (fun r : ℝ => g (r • e)) s := by
  obtain ⟨n,hn⟩ := exists_nat_gt s.re
  exact mellinConvergent_of_isBigO_rpow
    ((profile_continuous g e).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (profile_decay g he n) hn (profile_linear_zero e hg) (by linarith)

theorem profile_differentiable (_hk : 0 < k) (he : ‖e‖ = 1) (hg : g 0 = 0)
    {s : ℂ} (hs : 0 ≤ s.re) :
    DifferentiableAt ℂ (mellin (fun r : ℝ => g (r • e))) s := by
  obtain ⟨n,hn⟩ := exists_nat_gt s.re
  exact mellin_differentiableAt_of_isBigO_rpow
    ((profile_continuous g e).continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (profile_decay g he n) hn (profile_linear_zero e hg) (by linarith)

theorem profile_integrable_rpow (hk : 0 < k) (he : ‖e‖ = 1) (hg : g 0 = 0)
    {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ => r^(a-1) * ‖g (r • e)‖) (Ioi 0) := by
  have hs := profile_convergent hk he hg (s := (a:ℂ)) ha
  exact (mellin_convergent_iff_norm (s := (a:ℂ)) Subset.rfl measurableSet_Ioi
    (profile_continuous g e).aestronglyMeasurable).mp hs

theorem profile_integrable (hk : 0 < k) (he : ‖e‖ = 1) (hg : g 0 = 0) :
    IntegrableOn (fun r : ℝ => r^(2*k-1) * ‖g (r • e)‖) (Ioi 0) := by
  have h := profile_integrable_rpow hk he hg (a := ((2*k:ℕ):ℝ)) (by positivity)
  have hcast : ((2*k:ℕ):ℝ) - 1 = ((2*k-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k), Nat.cast_one]
  simp only [hcast,Real.rpow_natCast] at h
  exact h

theorem profile_bounded (hk : 0 < k) (he : ‖e‖ = 1) (hg : g 0 = 0) :
    ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2*k →
      ‖mellin (fun r : ℝ => g (r • e)) s‖ ≤ C := by
  let M (r : ℝ) := r^((0:ℝ)-1) * ‖g (r • e)‖ +
    r^((2:ℝ)*k-1) * ‖g (r • e)‖
  have hM : IntegrableOn M (Ioi 0) := (profile_integrable_rpow hk he hg le_rfl).add
    (profile_integrable_rpow hk he hg (a := 2*k) (by positivity))
  refine ⟨∫ r in Ioi 0, M r,?_⟩
  intro s hs hu
  unfold mellin
  apply norm_integral_le_of_norm_le hM
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  rw [norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos hr,Complex.sub_re,Complex.one_re]
  unfold M
  rcases le_total r 1 with hl|hl
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr hl
        (by linarith)) (norm_nonneg _)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl
        (by linarith)) (norm_nonneg _))

#print axioms profile_convergent
#print axioms profile_differentiable
#print axioms profile_integrable_rpow
#print axioms profile_integrable
#print axioms profile_bounded
end Sharpness.Mellin
