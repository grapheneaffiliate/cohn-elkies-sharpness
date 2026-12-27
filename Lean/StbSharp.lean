import StbFailure
import FullRigidity

/-! Weak convergence transfers exact support rigidity to an estimate on the centers of finite configurations. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem exceptional_zero (hd : 3 ≤ d) (hr : 0 < r) (T : ℝ) (he : 0 < ε)
    {μ : ProbabilityMeasure (Config d r)}
    (ha : Stationary (μ : Measure (Config d r)) Config.pts r (LP d r)) :
    (μ : Measure (Config d r)) (exceptional r T ε d) = 0 := by
  have h := (eight_and_twenty_four d hd r hr).mp (ha.sharp (by omega) hr)
  have hm : ∀ᵐ U ∂(μ : Measure (Config d r)), U ∉ exceptional r T ε d :=
    (((stationary_iff hr).mpr ha).rigid_ae hd hr).mono
      fun _ hu => exact_avoids hr h T he hu
  simpa [ae_iff] using hm

variable {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → Finset (Space d)}
    {L : ι → ℝ} {μ : ProbabilityMeasure (Config d r)}

omit [l.NeBot] in
theorem small_exceptional [Fact (0 < r)]
    {ν : ι → ProbabilityMeasure (Config d r)} (hν : Tendsto ν l (𝓝 μ))
    (hm : (μ : Measure (Config d r)) (exceptional r T ε d) = 0) (hc : 0 < c) :
    ∀ᶠ i in l, (ν i : Measure (Config d r)).real (exceptional r T ε d) < c := by
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν (exceptional_closed d r T ε)
  have ht := eventually_lt_of_limsup_lt (hl.trans_lt (hm.trans_lt (ENNReal.ofReal_pos.mpr hc)))
  filter_upwards [ht] with i hi
  exact (ENNReal.toReal_lt_of_lt_ofReal hi)

theorem bad_centers_rare [hr : Fact (0 < r)] (hd : 3 ≤ d) (he : 0 < ε)
    (hL : ∀ i, 0 < L i) (hl : Tendsto L l atTop)
    (hs : ∀ i, Separated r (u i : Set (Space d)))
    (hpad : ∀ R : ℝ, ∀ᶠ i in l, ∀ y ∈ u i, ‖y‖ + R ≤ L i)
    (hD : Tendsto (fun i => ((u i).card : ℝ) / vol d (L i)) l (𝓝 (LP d r)))
    (hμ : Tendsto (fun i => law (finiteView (u i) (hs i)) (hL i)) l (𝓝 μ))
    (T : ℝ) (hc : 0 < c) :
    ∀ᶠ i in l, ∀ t : Finset (Space d), t ⊆ u i →
      (∀ x ∈ t, ¬ Fits r T ε (viewed x (u i : Set (Space d)))) →
      (t.card : ℝ) < c * (u i).card := by
  have ha := finite_limit hL hl hs hpad hD hμ
  have hm := exceptional_zero hd hr.out T he ha
  let a := min (r/2) (ε/2)
  have hp := hr.out
  have hpos : 0 < a := by unfold a; positivity
  have hv := volume_pos d hpos
  have hLP := lp_pos d hp
  have hsmall := small_exceptional hμ hm (show 0 < c * (LP d r/2) * vol d a by positivity)
  filter_upwards [hsmall,hpad a,hD.eventually (lt_mem_nhds (half_lt_self hLP))]
    with i hi hi' hv'
  intro t ht hbad
  have hc' := exceptional_lower (finiteView (u i) (hs i)) (hL i) he
    (min_le_right (r/2) (ε/2)) (by linarith [min_le_left (r/2) (ε/2)])
    (show (t : Set (Space d)) ⊆ (u i : Set (Space d)) from ht)
    (fun x hx => hi' x (ht hx)) hbad
  have h₁ := lt_of_mul_lt_mul_right (hc'.trans_lt hi) hv.le
  have h₂ := h₁.trans (mul_lt_mul_of_pos_left hv' hc)
  rw [← mul_div_assoc] at h₂
  exact (div_lt_div_iff_of_pos_right (volume_pos d (hL i))).mp h₂

#print axioms exceptional_zero
#print axioms small_exceptional
#print axioms bad_centers_rare
end Sharpness.Packing.Stability
