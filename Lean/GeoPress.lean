import Sharpness.CECap
import Sharpness.CEDualApprox
import Sharpness.CEDensityScale
import SosDensity

/-! A uniform cost for compressing a packing through the contact radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

open scoped SchwartzMap
open HalfMass Finset
variable {q K b : ℝ}

theorem compressed_finite (hq : r/2 ≤ q) (hb : 0 < b)
    (hc : ∀ z : Space d, ∀ t : Finset (Space d),
      Separated (r/2) (t : Set (Space d)) → (∀ y ∈ t, y ∈ ball z r) → (t.card : ℝ) ≤ K)
    {g : 𝓢(Space d, ℂ)} (hg : Feasible g r)
    (hz : (g 0).re ≤ 1+b) (ht : ∀ x : Space d, q ≤ ‖x‖ → ‖x‖ < r → (g x).re ≤ b)
    (s : Finset (Space d)) (hs : Separated q (s : Set (Space d))) :
    ∑ x ∈ s, ∑ y ∈ s, (g (x-y)).re ≤ s.card * (1+b+K*b) := by
  classical
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine sum_le_sum fun x hx => ?_
  let t := (s.erase x).filter (fun y => dist x y < r)
  have hst : t ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
  have hK := hc x t (fun _ hy _ hz h => hq.trans (hs (hst hy) (hst hz) h))
    (fun y hy => mem_ball.mpr (by rw [dist_comm];exact (mem_filter.mp hy).2))
  have hm : ∑ y ∈ s.erase x, (g (x-y)).re ≤ ∑ y ∈ t, b := by
    change _ ≤ ∑ _y ∈ (s.erase x).filter (fun y => dist x y < r), b
    rw [sum_filter]
    refine sum_le_sum fun y hy => ?_
    have hne := (mem_erase.mp hy).1.symm
    split
    · rename_i hl
      exact ht _ (by rw [← dist_eq_norm];exact hs hx (mem_of_mem_erase hy) hne)
        (by rw [← dist_eq_norm];exact hl)
    · rename_i hl
      exact hg.tail _ (by rw [← dist_eq_norm];exact le_of_not_gt hl)
  rw [Finset.sum_const,nsmul_eq_mul] at hm
  rw [← Finset.add_sum_erase _ _ hx,sub_self]
  exact add_le_add hz (hm.trans (mul_le_mul_of_nonneg_right hK hb.le))

theorem rescale_lower (hd : 0 < d) (hr : 0 < r) (h : density d r = 1)
    (hq : 0 < q) (hl : q ≤ r) :
    1 + (r-q)/r ≤ (density d q).toReal := by
  rw [density_scale_real d r q hr hq,h,ENNReal.toReal_one,mul_one]
  have h1 := (one_le_div hq).mpr hl
  have h2 : r/q ≤ (r/q)^d := by simpa using pow_le_pow_right₀ h1 hd
  refine le_trans ?_ h2
  have h3 : (r-q)/r ≤ (r-q)/q :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hl) hq hl
  rw [sub_div _ _ q,div_self hq.ne'] at h3
  linarith

#print axioms compressed_finite
#print axioms rescale_lower
end Sharpness.Packing.Angular
