import Sharpness.Packing

/-!
# Passing finite-window bounds to upper density

An eventual estimate for all finite subsets implies finiteness of the
window itself. A shift by r contributes the exact Haar factor
(1+r/R)^d, which tends to one. No periodicity assumption is needed.
-/

set_option autoImplicit false

namespace Sharpness.Packing
open Filter MeasureTheory
open scoped Topology

private theorem bounded_encard {α : Type*} {U : Set α} {M : ℝ}
    (h : ∀ t : Finset α, (t : Set α) ⊆ U → (t.card : ℝ) ≤ M) :
    (U.encard : ENNReal) ≤ ENNReal.ofReal M := by
  have hf : U.Finite := by
    by_contra hi
    obtain ⟨n, hn⟩ := exists_nat_gt M
    obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hi n
    exact hn.not_ge (he ▸ h s hs)
  rw [hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (h hf.toFinset (by rw [hf.coe_toFinset]))

theorem window_factor (d : ℕ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    volume (Metric.ball (0 : Space d) (R+r)) =
      ENNReal.ofReal ((1+r/R)^d) * volume (Metric.ball (0 : Space d) R) := by
  have ha : (1+r/R)*R = R+r := by rw [add_mul, one_mul, div_mul_cancel₀ _ hR.ne']
  have hd : Module.finrank ℝ (Space d) = d := by simp [Space]
  rw [← ha, Measure.addHaar_ball_mul_of_pos volume _ (by positivity : 0 < 1+r/R), hd]

theorem window_limit (d : ℕ) (r : ℝ) (hr : 0 < r) (S : Set (Space d)) (c : ℝ) (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d),
      (s : Set (Space d)) ⊆ S ∩ Metric.ball 0 R →
      (s.card : ℝ) ≤ c * (1+ε) * (volume (Metric.ball (0 : Space d) (R+r))).toReal) :
    upper S ≤ ENNReal.ofReal c := by
  have ht : Tendsto (fun ε : ℝ => c * (1+ε)) (𝓝[>] 0) (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).add
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (α := ℝ) (x := 𝓝 0))))
  refine ge_of_tendsto (ENNReal.tendsto_ofReal ht) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hlim : Tendsto (fun R : ℝ => c*(1+ε)*(1+r/R)^d) atTop (𝓝 (c*(1+ε))) := by
    have hzero : Tendsto (fun R : ℝ => r/R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := c*(1+ε))).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add hzero).pow d)
  unfold upper
  rw [← (ENNReal.tendsto_ofReal hlim).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), h ε hε] with R hR hs
  have hpos := Metric.measure_ball_pos volume (0 : Space d) hR
  apply (ENNReal.div_le_iff hpos.ne' measure_ball_lt_top.ne).mpr
  refine (bounded_encard hs).trans_eq ?_
  rw [ENNReal.ofReal_mul (p := c*(1+ε)) (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    window_factor d hr hR, ENNReal.ofReal_mul (p := c*(1+ε)) (by positivity), mul_assoc]

#print axioms window_factor
#print axioms window_limit

end Sharpness.Packing
