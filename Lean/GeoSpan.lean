import GeoScale
import GeoShear

/-! Equality forces a fixed-size witness for every normalized symmetric strain. -/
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

variable {S : Op d} {t : ℝ}
variable {k η u : ℝ}

theorem find_pair (hn : ‖S‖ = 1) (hk : 1 < k) (hu : |u| ≤ 1/2)
    (hg : r ≤ (1-|u|)*(r+δ)) (hη : r^2 ≤ k^2 * (r^2 - 2*|u| * η))
    (hgap : Gap r δ s)
    (hbad : ¬Separated r ((window s c T).image (deform S k u) : Set (Space d))) :
    ∃ x ∈ window s c T, ∃ y ∈ window s c T, dist x y = r ∧
      η < |⟪S (x-y),x-y⟫| := by
  by_contra! h
  apply hbad
  intro x hx y hy hxy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  rw [dist_eq_norm,← map_sub]
  rcases hgap _ (in_window.mp hv).1 _ (in_window.mp hw).1
      (fun e => hxy (congrArg _ e)) with e | e
  · exact stretch hη ((dist_eq_norm _ _).symm.trans e) (h v hv w hw e)
  · rw [dist_eq_norm] at e
    exact hg.trans ((mul_le_mul_of_nonneg_left e (by linarith)).trans
      (norm_deform hn hk _))

end Strain
open Strain

def LocalSpan (r : ℝ) (f : Space d → ℂ) : Prop :=
  ∃ T > 0, ∃ η > 0, ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s →
    ∀ c : Space d, dist c 0 + T ≤ R → ∀ S : Op d, S.toLinearMap.IsSymmetric →
      ‖S‖ = 1 → ∃ x ∈ window s c T, ∃ y ∈ window s c T, dist x y = r ∧
        η < |⟪S (x-y),x-y⟫|

theorem local_span {δ : ℝ} (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1)
    (h : ContactGeometry r f δ) : LocalSpan r f := by
  obtain ⟨t,ht,ht',hg⟩ := choose_step hr h.positive
  obtain ⟨k,hk,hk₀,hk₁⟩ := choose_scale (Module.finrank ℝ (Space d)) ht ht'
  obtain ⟨η,hη,hη'⟩ := choose_size hr ht hk
  obtain ⟨T,hT,hT'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (no_compression hd hr hl h.opt hk₀ hk₁)).exists
  refine ⟨T,hT,η,hη,?_⟩
  intro R a s p c hc S hs hn
  obtain ⟨u,hu,hdet⟩ := det_choice hs hn ht ht'
  subst t
  have hi := deform_injective hn hk ht'
  let F := LinearEquiv.ofBijective (deform S k u)
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have hn' (v : Space d) : ‖v‖ / 2 ≤ ‖F v‖ := by
    exact le_trans (by nlinarith [norm_nonneg v]) (norm_deform (u:=u) hn hk v)
  exact find_pair hn hk ht' hg hη' (h.gap _ _ _ p)
    (hT' R a s p c hc F hn' (deform_det hk hdet))

#print axioms local_span
end Sharpness.Packing
