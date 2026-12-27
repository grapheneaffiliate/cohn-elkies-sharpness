import Sharpness.CEProbe
import Sharpness.CEInnerSum

/-! A dense window avoiding all marked locations has a potential lower
bound simultaneously on the whole interior. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Metric MeasureTheory
namespace Sharpness.Packing
variable {d : ℕ} {r R δ a : ℝ}

theorem near_full (hd : 0 < d) (hr : 0 < r) (hR : 0 < R)
    (hl : LP d r = 1) {U : Set (Space d)} (hs : CoveringPacking r U)
    {f : Space d → ℂ} (hf : IntegrableOptimizer r f) (ha' : DualApprox r f)
    (ha : 0 < a) (ha1 : a < 1) (hp : 0 < δ) :
    ∃ t : Finset (Space d), (∀ x ∈ t, x ∈ ball 0 R) ∧ a * vol d R < t.card ∧
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
      ∀ z ∈ ball (0 : Space d) (R-r), 1-δ ≤ ∑ x ∈ t, (f (z-x)).re := by
  classical
  obtain ⟨K,hK,hcap⟩ := window_cap (d:=d) hr R
  obtain ⟨T,s,u,hsub,hb,hu,hw,hcov⟩ := low_net hd hr hR hl hs ha' ha ha1 hK hp
  have hsep : Separated r (s : Set (Space d)) := fun _ hx _ hy => hs.sep (hsub hx) (hsub hy)
  have hb' (x) (hx : x ∈ s) : x ∈ ball (0 : Space d) (T+2*R) :=
    ball_subset_ball (by linarith : T ≤ T+2*R) (hb x hx)
  obtain ⟨z,_,t,ht,htz,hpen⟩ := penalty_average hb' hu hw
  have hvol : 0 < vol d R :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) hR).ne' measure_ball_lt_top.ne
  have htcap := hcap z t (fun _ hx _ hy hn => hsep (ht hx) (ht hy) hn) htz
  have hnone (x : Space d) (hx : x ∈ u) (hxz : dist x z < R) : False := by
    have hm : x ∈ u.filter (fun x => dist x z < R) := Finset.mem_filter.mpr ⟨hx,hxz⟩
    have hone : (1:ℝ) ≤ ((u.filter (fun x => dist x z < R)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨x,hm⟩
    linarith only [mul_pos ha hvol,le_mul_of_one_le_right hK.le hone,htcap,hpen]
  have hcnt : a * vol d R < t.card := lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg hK.le (Nat.cast_nonneg _))) hpen
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < t.card by exact_mod_cast ((mul_pos ha hvol).trans hcnt))
  have hz : dist z 0 < T+R := by
    have hxz := mem_ball.mp (htz x hx)
    have hxt := mem_ball.mp (hb x (ht hx))
    linarith [dist_triangle z x 0,dist_comm z x]
  let w := s.filter (fun x => dist x z < R)
  have htw : t ⊆ w := fun x hx => Finset.mem_filter.mpr ⟨ht hx,htz x hx⟩
  refine ⟨w.image (fun x => x-z),?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [mem_ball,dist_zero_right,← dist_eq_norm]
    exact (Finset.mem_filter.mp hy).2
  · rw [Finset.card_image_of_injective _ sub_left_injective]
    exact hcnt.trans_le (by exact_mod_cast Finset.card_le_card htw)
  · intro x hx y hy hne
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    rw [dist_sub_right,sub_sub_sub_cancel_right]
    have hbu := hsub (Finset.mem_filter.mp hb).1
    have hcu := hsub (Finset.mem_filter.mp hc).1
    have hbc : b ≠ c := fun h => hne (by rw [h])
    exact ⟨hs.sep hbu hcu hbc, hs.persist _ hbu _ hcu hbc⟩
  · intro y hy
    apply le_trans _ (inner_sum hf hr s z y hy)
    have hyz : dist (y+z) z < R-r := by simpa [mem_ball] using hy
    have hyb : y+z ∈ ball (0 : Space d) (T+2*R) :=
      mem_ball.mpr (by linarith [dist_triangle (y+z) z 0])
    apply le_of_not_gt
    intro h
    obtain ⟨b,hbu,hby⟩ := hcov _ hyb h
    exact hnone _ hbu (by linarith [dist_triangle b (y+z) z, dist_comm b (y+z)])

#print axioms near_full
end Sharpness.Packing
