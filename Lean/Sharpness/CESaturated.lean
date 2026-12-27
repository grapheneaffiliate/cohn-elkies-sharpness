import Sharpness.CEInsertion
import Sharpness.CEAugment
import Sharpness.CEPenalty
import Sharpness.CECap

/-! At equality, one can simultaneously impose persistence, high density
and local saturation. The input does not require an attaining test function. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Filter Metric MeasureTheory
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r R a : ℝ}

def SaturatedPatch (r R a : ℝ) (s : Finset (Space d)) : Prop :=
  (∀ x ∈ s, x ∈ ball 0 R) ∧ a * vol d R < s.card ∧
  (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y ∧ Persistent r (x-y)) ∧
  ∀ z ∈ ball (0 : Space d) (R-r), ∃ x ∈ s, dist z x < r

theorem saturated_patch (hd : 0 < d) (hr : 0 < r)
    (hl : LP d r = 1) (he : density d r = 1)
    (ha : 0 < a) (ha1 : a < 1) (hR : 0 < R) :
    ∃ s : Finset (Space d), SaturatedPatch r R a s := by
  classical
  obtain ⟨K,hK,hcap⟩ := window_cap (d:=d) hr R
  obtain ⟨T,s,hb,hp,hbudget⟩ := insertion_budget hd hr hl he ha ha1 hK hR
  have hs : Separated r (s : Set (Space d)) := fun _ hx _ hy hne => (hp _ hx _ hy hne).1
  have hb' (x) (hx : x ∈ s) : x ∈ ball (0 : Space d) (T+2*R) :=
    ball_subset_ball (by linarith : T ≤ T+2*R) (hb x hx)
  obtain ⟨u,hu,hsep,hbu,hcov⟩ := augment d hr hs hb'
  obtain ⟨z,_,t,ht,htz,hw⟩ := penalty_average (u:=u \ s) hb'
    (fun x hx => hbu x (Finset.mem_sdiff.mp hx).1) (hbudget u hu hsep hbu)
  have hvol : 0 < vol d R :=
    ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) hR).ne' measure_ball_lt_top.ne
  have htcap := hcap z t (fun _ hx _ hy hn => hs (ht hx) (ht hy) hn) htz
  have hnone (x : Space d) (hx : x ∈ u) (hxz : dist x z < R) : x ∈ s := by
    by_contra hn
    have hm : x ∈ (u \ s).filter (fun x => dist x z < R) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,hn⟩,hxz⟩
    have hone : (1:ℝ) ≤ ((u \ s).filter (fun x => dist x z < R)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨x,hm⟩
    linarith only [mul_pos ha hvol,le_mul_of_one_le_right hK.le hone,htcap,hw]
  have hcnt : a * vol d R < t.card := lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg hK.le (Nat.cast_nonneg _))) hw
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
    exact hp b (Finset.mem_filter.mp hb).1 c (Finset.mem_filter.mp hc).1
      (fun h => hne (by rw [h]))
  · intro y hy
    have hyz : dist (y+z) z < R-r := by simpa [mem_ball] using hy
    have hyb : y+z ∈ ball (0 : Space d) (T+2*R) :=
      mem_ball.mpr (by linarith [dist_triangle (y+z) z 0])
    obtain ⟨b,hbu,hby⟩ := hcov _ hyb
    have hbz : dist b z < R := by linarith [dist_triangle b (y+z) z, dist_comm b (y+z)]
    refine ⟨b-z,Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨hnone b hbu hbz,hbz⟩,rfl⟩,?_⟩
    simpa only [add_sub_cancel_right] using
      (show dist (y+z-z) (b-z) < r by rw [dist_sub_right]; exact hby)

#print axioms saturated_patch
end Sharpness.Packing
