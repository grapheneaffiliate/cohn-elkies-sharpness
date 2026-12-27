import GeoCeiling

/-! No uniformly volume-decreasing linear deformation can preserve all separations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Strain
variable {L T δ : ℝ} {c y z : Space d}

variable {b W : ℝ}

theorem deform_bound (hW : 0 < W) (hcap : WindowCap d r W b)
    (F : Space d ≃ₗ[ℝ] Space d) (hF : ∀ v, ‖v‖ / 2 ≤ ‖F v‖)
    (hs : Separated r ((window s c T).image F : Set (Space d))) :
    ((window s c T).card : ℝ) ≤ b * (|LinearMap.det (F : Space d →ₗ[ℝ] Space d)| *
      vol d (T+2*W)) := by
  classical
  let B := F '' ball c (T+2*W)
  have hm : MeasurableSet B :=
    (F.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ isOpen_ball).measurableSet
  have he : volume B = ENNReal.ofReal |LinearMap.det (F : Space d →ₗ[ℝ] Space d)| *
      volume (ball (0 : Space d) (T+2*W)) := by
    rw [← Measure.addHaar_ball_center volume c]
    exact Measure.addHaar_image_linearMap volume (F : Space d →ₗ[ℝ] Space d) _
  have hfin : volume B ≠ ⊤ := by
    rw [he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  have hcov : ∀ x ∈ (window s c T).image F, ball x W ⊆ B := by
    intro x hx z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨u,rfl⟩ := F.surjective z
    refine ⟨u,mem_ball.mpr ?_,rfl⟩
    have h := hF (u-y)
    rw [map_sub,← dist_eq_norm,← dist_eq_norm] at h
    linarith only [mem_ball.mp hz, h, (in_window.mp hy).2,dist_triangle u y c]
  have h := envelope hW hcap hs hm hfin hcov
  rw [card_image_of_injective _ F.injective,measureReal_def,he,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at h
  exact h

theorem no_compression (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (hf : IntegrableOptimizer r f) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∀ᶠ T : ℝ in atTop, ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s →
      ∀ c : Space d, dist c 0 + T ≤ R → ∀ F : Space d ≃ₗ[ℝ] Space d,
      (∀ v, ‖v‖/2 ≤ ‖F v‖) → |LinearMap.det (F : Space d →ₗ[ℝ] Space d)| ≤ q →
      ¬Separated r ((window s c T).image F : Set (Space d)) := by
  let b := (1+q)/(2*q)
  have hb : 1 < b := by unfold b; rw [lt_div_iff₀ (by positivity)];linarith
  have hb' : b * q < 1 := by unfold b;field_simp;linarith
  have hb0 := zero_lt_one.trans hb
  obtain ⟨W,hW,hcap⟩ := cap_exists hd hr (hl.trans_lt hb)
  filter_upwards [dense_window hf (mul_pos hb0 hq) hb' (show 0 < 2*W by positivity) hr] with T hT
  intro R a s p c hc F hF hdet hs
  have h := deform_bound hW hcap F hF hs
  rw [← mul_assoc] at h
  exact (hT R a s p c hc).not_ge (h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdet hb0.le) ENNReal.toReal_nonneg))

#print axioms no_compression
end Strain
end Sharpness.Packing
