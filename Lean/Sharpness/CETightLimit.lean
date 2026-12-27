import Sharpness.CESpectralTail

/-! Passage to limits on the full Euclidean space from a uniform
bound on the mass outside a fixed ball for each tolerance. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Metric Filter MeasureTheory
open scoped Topology ENNReal FourierTransform SchwartzMap Real RealInnerProductSpace
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {u : ℕ → Space d → ℂ} {v : Space d → ℂ}

theorem mass_limit {μ : Measure (Space d)} {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ n, Integrable (u n) μ) (hc : ∀ n, Continuous (u n))
    (hv : Continuous v) (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hm : ∀ᶠ n in atTop, (∫ x, ‖u n x‖ ∂μ) ≤ C) :
    Integrable v μ ∧ (∫ x, ‖v x‖ ∂μ) ≤ C := by
  have hf := lintegral_liminf_le (μ:=μ) (u:=atTop) (f:=fun n x => ‖u n x‖ₑ)
    (fun n => (hc n).measurable.eNorm)
  have hl (x) : liminf (fun n => ‖u n x‖ₑ) atTop = ‖v x‖ₑ := (ht x).eNorm.liminf_eq
  simp_rw [hl] at hf
  have hb : (∫⁻ x, ‖v x‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    refine hf.trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro b hb
    obtain ⟨n,h₁,h₂⟩ := (hb.and hm).exists
    refine h₁.trans ?_
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    exact ENNReal.ofReal_le_ofReal h₂
  have hvi : Integrable v μ := ⟨hv.aestronglyMeasurable,hb.trans_lt ENNReal.ofReal_lt_top⟩
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hvi] at hb
  exact ⟨hvi,(ENNReal.ofReal_le_ofReal_iff hC).mp hb⟩

def MassTight (u : ℕ → Space d → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ n in atTop, (∫ x in (closedBall (0:Space d) B)ᶜ, ‖u n x‖) ≤ ε

theorem tight_limit (hi : ∀ n, Integrable (u n)) (hc : ∀ n, Continuous (u n))
    (hv : Continuous v) (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hb : ∀ n x, ‖u n x‖ ≤ 2) (hm : MassTight u) :
    Integrable v ∧ Tendsto (fun n => ∫ x, u n x) atTop (𝓝 (∫ x, v x)) := by
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ S : Set (Space d), MeasurableSet S ∧ IsCompact S ∧
      IntegrableOn v Sᶜ ∧ (∫ x in Sᶜ, ‖v x‖) ≤ ε ∧
        ∀ᶠ n in atTop, (∫ x in Sᶜ, ‖u n x‖) ≤ ε := by
    obtain ⟨B,_,h⟩ := hm ε hε
    obtain ⟨h₁,h₂⟩ := mass_limit hε.le (fun n => (hi n).integrableOn) hc hv ht h
    exact ⟨_,measurableSet_closedBall,isCompact_closedBall _ _,h₁,h₂,h⟩
  have hvi : Integrable v := by
    obtain ⟨S,_,hk,hout,_,_⟩ := htail 1 one_pos
    have hh : IntegrableOn v (S ∪ Sᶜ) := integrableOn_union.mpr ⟨hv.continuousOn.integrableOn_compact hk,hout⟩
    simpa using hh
  refine ⟨hvi,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have ht' : 0 < ε/3 := by positivity
  obtain ⟨S,hs,hk,_,hvs,hus⟩ := htail _ ht'
  have hloc : Tendsto (fun n => ∫ x in S, u n x) atTop (𝓝 (∫ x in S, v x)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun n => (hc n).aestronglyMeasurable) (integrableOn_const hk.measure_lt_top.ne)
      (fun n => .of_forall (hb n)) (.of_forall ht)
  filter_upwards [hus,Metric.tendsto_nhds.mp hloc _ ht'] with n hn hx
  rw [← integral_add_compl hs (hi n),← integral_add_compl hs hvi]
  have htail' : dist (∫ x in Sᶜ, u n x) (∫ x in Sᶜ, v x) ≤ ε/3 + ε/3 := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_integral_le_integral_norm _).trans hn) ((norm_integral_le_integral_norm _).trans hvs))
  exact (dist_add_add_le _ _ _ _).trans_lt ((add_lt_add_of_lt_of_le hx htail').trans_le (by linarith))

#print axioms mass_limit
#print axioms tight_limit
end Sharpness.Packing
