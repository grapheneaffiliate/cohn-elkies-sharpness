import Sharpness.Phragmen
import Sharpness.Jensen

/-!
# Sharp tradeoff for two entire profiles

The hypotheses are positive real zeros counted with their actual
multiplicities, exponential decay on the positive ray, and global
growth envelopes. No angular inequality or disk estimate is assumed.
-/

set_option autoImplicit false
open Real

namespace Sharpness

theorem expanding_disks {F : ℂ → ℂ} {K C δ : ℝ}
    (hf : Differentiable ℂ F) (hc : 0 ≤ C)
    (rate : HasRate F K) (growth : Envelope F C) (zeros : LowerDensity F δ) :
    JensenDisks F K C δ := by
  intro θ hθ hπ
  obtain ⟨ρ, hρ, hρ', inside⟩ := disk_inside hθ
  refine ⟨ρ, hρ, ?_⟩
  intro k m b γ hk hm hb hγ hγδ angle
  obtain ⟨D, hD, hd⟩ := growth m hm
  obtain ⟨M, hM, bound⟩ := two_sectors hf hθ hπ (hc.trans hm.le) hb.le hD hd
    (rate.1 _ hk) angle
  have hγ' := (div_pos hb Real.pi_pos).trans hγ
  obtain ⟨a, hγa, haδ⟩ := exists_between hγδ
  obtain ⟨L, hL, count⟩ := zeros.total_tilt hf k (hγ'.trans hγa) haδ
  refine ⟨M, L, hL, ?_⟩
  intro x hx hr hx'
  refine jensen_disk (differentiable_tilt hf k) hx' hM hb.le hL hγ' hγa hr ?_ ?_
  · intro r hl hle
    exact count x r hl (hle.trans (mul_le_of_le_one_left hx.le hρ'.le))
  · intro z hz
    exact bound z (inside _ hx z hz)

theorem indicator_of_entire {F : ℂ → ℂ} {K J δ : ℝ}
    (hf : Differentiable ℂ F) (hj : 0 < J) (hδ : 0 < δ)
    (rate : HasRate F K) (growth : Envelope F (π ^ 2 / (2 * J))) (zeros : LowerDensity F δ) :
    Indicator K J δ :=
  indicator_of_disks hδ rate (expanding_disks hf (by positivity) rate growth zeros)

/-- Paired density theorem for entire profiles, at their finite
positive optimal rates. Lower density bounds need not be maximal. -/
theorem density_from_analytic_data {F J : ℂ → ℂ} {k l α β : ℝ}
    (hf : Differentiable ℂ F) (hj : Differentiable ℂ J)
    (hk : 0 < k) (hl : 0 < l) (ha : 0 < α) (hb : 0 < β)
    (rk : HasRate F k) (rl : HasRate J l)
    (gf : Envelope F (π ^ 2 / (2 * l))) (gj : Envelope J (π ^ 2 / (2 * k)))
    (zf : LowerDensity F α) (zj : LowerDensity J β) :
    k * l / π ^ 2 + α * β ≤ 1 :=
  paired_density hk hl ha hb
    (indicator_of_entire hf hl ha rk gf zf) (indicator_of_entire hj hk hb rl gj zj)

end Sharpness

#print axioms Sharpness.expanding_disks
#print axioms Sharpness.indicator_of_entire
#print axioms Sharpness.density_from_analytic_data
