import RgdLocal

/-! At optimal intensity almost every sample attains the optimum in upper number density. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}
variable [IsProbabilityMeasure μ]

theorem Stationary.rare (ha : Stationary μ A r (LP d r))
    (hd : 0 < d) (hr : 0 < r) (hc : c < LP d r) (T : ℝ) :
    μ {ω | ∀ R : ℝ, T ≤ R → number (A ω) R ≤ c * vol d R} = 0 := by
  let B := {ω | ∀ R : ℝ, T ≤ R → number (A ω) R ≤ c * vol d R}
  by_contra hn
  have hp : 0 < μ.real B := ENNReal.toReal_pos hn (measure_ne_top _ _)
  let ε := (LP d r - c) * μ.real B / 2
  have hε : 0 < ε := half_pos (mul_pos (sub_pos.mpr hc) hp)
  obtain ⟨R,hR,ht,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop T).and (uniform hd hr (lt_add_of_pos_right _ hε)))).exists
  let g (ω : Ω) := (LP d r + ε) * vol d R - number (A ω) R
  have hg : Integrable g μ := (integrable_const _).sub (ha.integrable (lp_pos d hr) hR)
  have hz : 0 ≤ᵐ[μ] g := ae_of_all _ (fun ω => sub_nonneg.mpr (hb _ (ha.sep ω)))
  have hi : (∫ ω, g ω ∂μ) = ε * vol d R := by
    unfold g
    rw [integral_sub (integrable_const _) (ha.integrable (lp_pos d hr) hR),
      integral_const,probReal_univ,one_smul,ha.intensity R hR]
    ring
  have hv := volume_pos d hR
  let t := (LP d r - c) * vol d R
  have ht' : 0 < t := mul_pos (sub_pos.mpr hc) hv
  have hsub : B ⊆ {ω | t ≤ g ω} := by
    intro ω hω
    change t ≤ g ω
    unfold t g
    linarith [hω R ht,mul_pos hε hv]
  have he := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) ht'.le).trans
    (mul_meas_ge_le_integral_of_nonneg hz hg t)
  rw [hi] at he
  apply (mul_pos hε hv).not_ge
  unfold t at he
  unfold ε at he ⊢
  linarith

theorem Stationary.high (ha : Stationary μ A r (LP d r))
    (hd : 0 < d) (hr : 0 < r) (hc : c < LP d r) :
    ∀ᵐ ω ∂μ, ENNReal.ofReal c ≤ upper (A ω) := by
  have h (n : ℕ) : ∀ᵐ ω ∂μ, ¬∀ R : ℝ, n ≤ R → number (A ω) R ≤ c * vol d R := by
    rw [ae_iff]
    simpa only [not_not] using ha.rare hd hr hc n
  filter_upwards [ae_all_iff.mpr h] with ω hw
  by_contra! hlt
  obtain ⟨T,hT⟩ := eventually_atTop.1 (count_upper hr (ha.sep ω) hlt)
  obtain ⟨n,hn⟩ := exists_nat_gt T
  exact hw n (fun R hR => hT R (hn.le.trans hR))

theorem Stationary.sharp (ha : Stationary μ A r (LP d r))
    (hd : 0 < d) (hr : 0 < r) : density d r = ENNReal.ofReal (LP d r) := by
  apply (cohn_elkies d hd r hr).antisymm
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  have ht : b ≠ ∞ := (hb'.trans_le le_top).ne
  rw [← ENNReal.ofReal_toReal ht] at hb hb'
  obtain ⟨ω,hω⟩ := (ha.high hd hr ((ENNReal.ofReal_lt_ofReal_iff (lp_pos d hr)).mp hb')).exists
  exact hb.not_ge (hω.trans (le_iSup_of_le (A ω) <| le_iSup_of_le (ha.sep ω) le_rfl))


#print axioms Stationary.rare
#print axioms Stationary.high
#print axioms Stationary.sharp
end Sharpness.Packing.Rigidity
