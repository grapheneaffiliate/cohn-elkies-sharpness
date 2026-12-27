import Refutations
import CutoffAndPatches
import StbWitness
import StbFixed

/-!
# Classification, rigidity and finite local stability
All statements quantify over arbitrary positive separation. The density
uses all subsets of Euclidean space. Neither optimum is assumed attained.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology Real Pointwise
namespace Sharpness.Packing
open Rigidity Stability

/-- A uniform estimate on the fraction of centers whose window cannot be
matched to any centered orthogonal image of the model. -/
theorem centered_stability (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r)
    (T ε c : ℝ) (hT : 0 < T) (he : 0 < ε) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d),
      Separated r (s : Set (Space d)) → (∀ x ∈ s, x ∈ ball 0 R) →
      (LP d r-δ)*vol d R ≤ s.card → ∀ t : Finset (Space d), t ⊆ s →
      (∀ x ∈ t, ¬ ((d = 8 ∨ d = 24) ∧
        ∃ e : Orth d, Close T ε (copy r e) (viewed x (s : Set (Space d))))) →
      (t.card:ℝ) < c*s.card := by
  obtain ⟨δ,hδ,h⟩ := finite_stability hd hr (T+ε) (half_pos he) hc
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with R hR
  intro s hs hb hn t ht hbad
  refine hR s hs hb hn t ht ?_
  intro x hx hf
  exact hbad x hx ⟨hf.1,centered_fit (ht hx) hT he hf⟩

/-- One entry point for both density conventions, strict exclusion, the finite
patch criterion, periodic and stationary rigidity, and the translation limit
assertion for a possibly nonperiodic deterministic maximizer. -/
theorem classification_complete (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr : 0 < r) :
    0 < Audit.fourierValue d r ∧
    Audit.packingValue d r ≤ ENNReal.ofReal (Audit.fourierValue d r) ∧
    (Audit.packingValue d r = ENNReal.ofReal (Audit.fourierValue d r) ↔ d = 8 ∨ d = 24) ∧
    (Audit.packingValue d r < ENNReal.ofReal (Audit.fourierValue d r) ↔ d ≠ 8 ∧ d ≠ 24) ∧
    (SpherePackingConstant d =
      volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r/2)) *
        ENNReal.ofReal (Audit.fourierValue d r) ↔ d = 8 ∨ d = 24) ∧
    (density d r = ENNReal.ofReal (LP d r) ↔ Patches d (unitRadius d)) ∧
    (∀ S : Set (Space d),
      ((Separated r S ∧ PeriodLattice S ∧ upper S = ENNReal.ofReal (LP d r)) ↔
        (d = 8 ∨ d = 24) ∧ Shape r S) ∧
      (Volume.Realized r (LP d r) S ↔ (d = 8 ∨ d = 24) ∧ Shape r S)) ∧
    (∀ S : Set (Space d), ∀ hs : Separated r S,
      upper S = ENNReal.ofReal (LP d r) →
      (d = 8 ∨ d = 24) ∧ ∃ (Y : Config d r) (x : ℕ → Space d),
        Shape r Y.pts ∧ 0 ∈ Y.pts ∧ (∀ i, x i ∈ S) ∧
        Tendsto (fun i => ‖x i‖) atTop atTop ∧
        Tendsto (fun i => shift (x i) (⟨S,hs⟩ : Config d r)) atTop (𝓝 Y)) := by
  obtain ⟨hle,heq⟩ := Audit.full_statement d hd r hr
  obtain ⟨_,hv,hlt⟩ := full_values d hd r hr
  refine ⟨?_,hle,heq,?_,hv,equality_iff_finite hd hr,sharp_configurations d hd r hr,
    fun _ hs hu => model_in_hull hd hr hs hu⟩
  · rw [Audit.fourier_eq]
    exact lp_pos d hr
  rw [Audit.packing_eq,Audit.fourier_eq]
  exact hlt

#print axioms centered_stability
#print axioms classification_complete
end Sharpness.Packing
