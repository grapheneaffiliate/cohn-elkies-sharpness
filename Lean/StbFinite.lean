import StbSharp
import StbPad

/-! Uniform finite local stability near the optimized Fourier bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

/-- For any fixed window, tolerance and positive error fraction, every sufficiently
large, sufficiently dense separated set has fewer than that fraction of exceptional
centers. Both the size cutoff and the density slack are uniform in the set. -/
theorem finite_stability (hd : 3 ≤ d) (hr : 0 < r) (T : ℝ)
    (he : 0 < ε) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d),
      Separated r (s : Set (Space d)) → (∀ x ∈ s, x ∈ ball 0 R) →
      (LP d r-δ)*vol d R ≤ s.card → ∀ t : Finset (Space d), t ⊆ s →
      (∀ x ∈ t, ¬ Fits r T ε (viewed x (s : Set (Space d)))) →
      (t.card:ℝ) < c*s.card := by
  let _ : Fact (0 < r) := ⟨hr⟩
  by_contra! hn
  let e (i : ℕ) := 1/((i:ℝ)+1)
  have hseries (i : ℕ) : ∃ (L : ℝ) (u v : Finset (Space d)), (i:ℝ) < L ∧
      Separated r (u : Set (Space d)) ∧
      (∀ y ∈ u, ‖y‖ + ((i:ℝ)+1) ≤ L) ∧ |(u.card:ℝ) / vol d L - LP d r| < e i ∧
      v ⊆ u ∧ (∀ x ∈ v, ¬ Fits r T ε (viewed x (u : Set (Space d)))) ∧
      c*u.card ≤ (v.card:ℝ) := by
    have he' : 0 < e i := by unfold e; positivity
    have hp := padded_count (d:=d) (by omega) hr (show 0 < (i:ℝ)+1 by positivity) he'
    have hv := hn (e i/2) (half_pos he')
    obtain ⟨R,⟨s,hs,hb,hD,t,hsub,hb',ht⟩,hR,hw⟩ :=
      (hv.and_eventually ((eventually_gt_atTop (0:ℝ)).and hp)).exists
    refine ⟨R+((i:ℝ)+1),s,t,by linarith,hs,?_,hw s hs hb hD,hsub,hb',ht⟩
    intro y hy
    exact add_le_add_left (by simpa [mem_ball] using (mem_ball.mp (hb y hy)).le) _
  choose L u v h using hseries
  have hL (i : ℕ) : 0 < L i := (Nat.cast_nonneg i).trans_lt (h i).1
  have hl : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun i => (h i).1.le) tendsto_natCast_atTop_atTop
  have hs (i) := (h i).2.1
  have hpad (R : ℝ) : ∀ᶠ i in atTop, ∀ y ∈ u i, ‖y‖ + R ≤ L i := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop R)] with i hi
    intro y hy
    exact le_trans (add_le_add_right (by linarith : R ≤ (i:ℝ)+1) _) ((h i).2.2.1 y hy)
  have hD : Tendsto (fun i => ((u i).card : ℝ) / vol d (L i)) atTop (𝓝 (LP d r)) := by
    have hzero : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hzero.eventually (gt_mem_nhds hδ)] with i hi
    rw [Real.dist_eq]
    exact (h i).2.2.2.1.trans hi
  obtain ⟨μ,l,hnl,hle,hμ⟩ := weak_limit (fun i => law (finiteView (u i) (hs i)) (hL i))
  have hh := bad_centers_rare hd he hL (hl.mono_left hle) hs
    (fun R => (hpad R).filter_mono hle) (hD.mono_left hle) hμ T hc
  obtain ⟨i,hi⟩ := hh.exists
  obtain ⟨hsub,hb,ht⟩ := (h i).2.2.2.2
  exact ht.not_gt (hi (v i) hsub hb)

#print axioms finite_stability
end Sharpness.Packing.Stability
