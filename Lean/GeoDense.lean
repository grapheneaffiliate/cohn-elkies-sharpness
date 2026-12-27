import GeoMass
import Sharpness.CEVolume

/-! No large subwindow of the deep interior can have low density. -/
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

theorem sub_lim (L : ℝ) : Tendsto (fun T : ℝ => T-L) atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [eventually_ge_atTop (a+L)] with R hR
  linarith

theorem eventual_lower (hf : IntegrableOptimizer r f) {b a : ℝ} (hb : 0 < b)
    (hb' : b < 1) (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, ∀ c : Space d, ∀ s : Finset (Space d),
      (∀ z ∈ ball c T, 1 ≤ ∑ x ∈ s, (f (z-x)).re) → b * vol d (T+a) < s.card := by
  let ε := (1-b)/(2*b)
  have hε : 0 < ε := div_pos (sub_pos.mpr hb') (by positivity)
  have h₁ : b*(1+ε) < 1 := by
    have hh : b * ε = (1-b)/2 := by unfold ε;field_simp
    linarith
  obtain ⟨L,hL,hle⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((mod_limit hf).eventually (gt_mem_nhds hε))).exists
  have ht : Tendsto (fun T : ℝ => T-L) atTop atTop := sub_lim _
  filter_upwards [ht.eventually (volume_padding d (L+a) (by positivity)
    (by positivity) h₁)] with T hT
  intro c s hs
  have hm := mass hf hL hs
  rw [one_mul,show T-L+(L+a) = T+a by ring] at hT
  have hle' : (∫ z, modErr L f z) < ε := hle
  have hi := hT.trans_le (hm.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hle'.le) (by positivity)))
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 1+ε)
  linarith only [hi]

def window (s : Finset (Space d)) (c : Space d) (T : ℝ) :=
  s.filter (fun x => dist x c < T)

theorem window_sub (s : Finset (Space d)) (c : Space d) (T : ℝ) : window s c T ⊆ s :=
  filter_subset _ _

theorem in_window {x : Space d} : x ∈ window s c T ↔ x ∈ s ∧ dist x c < T := mem_filter

theorem lower_window (hf : IntegrableOptimizer r f) (p : ContactPatch r R a f s)
    (hi : dist c 0 + T ≤ R-r)
    (z : Space d) (hz : z ∈ ball c T) :
    1 ≤ ∑ x ∈ window s c (T+r), (f (z-x)).re := by
  refine (p.lower z ?_).trans (sum_le_sum_of_subset_of_nonpos (window_sub _ _ _) ?_)
  · rw [mem_ball] at hz ⊢
    linarith only [dist_triangle z c 0,hz,hi]
  · intro y hy hn
    refine hf.tail _ ?_
    rw [← dist_eq_norm]
    by_contra! hl
    exact hn (in_window.mpr ⟨hy,by
      linarith only [hl,mem_ball.mp hz,dist_comm z y,dist_triangle y z c]⟩)

theorem dense_window (hf : IntegrableOptimizer r f) {b P : ℝ} (hb : 0 < b)
    (hb' : b < 1) (hP : 0 < P) (hr : 0 < r) :
    ∀ᶠ T : ℝ in atTop, ∀ R a : ℝ, ∀ s : Finset (Space d), ContactPatch r R a f s →
      ∀ c : Space d, dist c 0 + T ≤ R →
      b * vol d (T+P) < (window s c T).card := by
  have ht : Tendsto (fun T : ℝ => T-r) atTop atTop := sub_lim _
  filter_upwards [ht.eventually (eventual_lower hf hb hb' (add_pos hr hP))] with T hT
  intro R a s p c h
  have h' := hT c _ (lower_window (T:=T-r) hf p (c:=c) (by linarith))
  rwa [sub_add_cancel,show T-r+(r+P) = T+P by ring] at h'

#print axioms eventual_lower
#print axioms dense_window
end Strain
end Sharpness.Packing
