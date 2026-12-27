import HolStrip

/-! Boundary uniqueness on a strip using the maximum principle and interior analytic continuation. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

theorem zero_closure (hb : 0 < b) : (0:ℂ) ∈ closure (strip b) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min b ε / 2
  have ht : 0 < t := by unfold t;positivity
  have h₁ : t < b := by unfold t;linarith [min_le_left b ε]
  have h₂ : t < ε := by unfold t;linarith [min_le_right b ε]
  refine ⟨pole 0 (-t),?_,?_⟩
  · simp only [strip,Set.mem_ofPred_eq,pole_im]
    constructor <;> linarith
  have h : dist (pole 0 0) (pole 0 (-t)) < ε := by
    rw [pole_dist,zero_sub,neg_neg,abs_of_pos ht]
    exact h₂
  simpa [pole] using h

theorem strip_zero (hb : 0 < b)
    (hd : DifferentiableOn ℂ H (strip b)) (hc : ContinuousOn H (band b))
    (he : ∀ᶠ v : ℝ in 𝓝 a, H v = 0) : H 0 = 0 := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp he
  let r := min b δ / 4
  have hr : 0 < r := by unfold r;positivity
  have h₁ : 3*r < b := by unfold r;linarith [min_le_left b δ]
  have h₂ : 3*r < δ := by unfold r;linarith [min_le_right b δ]
  have ha := cap_zero hr h₁ hd hc (a:=a) (fun v hv => h (by rw [Real.dist_eq];exact hv.trans h₂))
  let w := pole a (-(r/2))
  have hw : w ∈ cap a r := by
    refine ⟨mem_ball.mpr ?_,?_⟩
    · unfold w
      rw [pole_dist,abs_of_neg (by linarith : -(r/2)-r < 0)]
      linarith
    change (pole a (-(r/2))).im < 0
    rw [pole_im]
    linarith
  have hw' : w ∈ strip b := ⟨(cap_strip hr h₁ (subset_closure hw)).1,hw.2⟩
  have hi : Set.EqOn H (fun _ => 0) (strip b) :=
    (hd.analyticOnNhd (strip_open _)).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (strip_convex _).isPreconnected hw' (ha.eventuallyEq_of_mem
        ((cap_open _ _).mem_nhds hw))
  have hs : insert (0:ℂ) (strip b) ⊆ band b := by
    apply Set.insert_subset_iff.mpr
    exact ⟨⟨by simp [hb.le],by simp⟩,in_band _⟩
  have ht : insert (0:ℂ) (strip b) ⊆ closure (strip b) :=
    Set.insert_subset_iff.mpr ⟨zero_closure hb,subset_closure⟩
  exact hi.of_subset_closure (hc.mono hs) continuousOn_const (Set.subset_insert _ _) ht
    (Set.mem_insert _ _)

#print axioms strip_zero
end Boundary
end Sharpness.Packing.Horizon
