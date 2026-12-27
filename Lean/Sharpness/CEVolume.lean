import Sharpness.CEWindow

/-! Fixed additive padding of a large ball preserves any strict coefficient gap. -/

set_option autoImplicit false
open Filter MeasureTheory Metric
open scoped Topology
namespace Sharpness.Packing

theorem volume_padding (d : ℕ) (a : ℝ) (ha : 0 < a)
    {b c : ℝ} (hb : 0 < b) (hlt : b < c) :
    ∀ᶠ R : ℝ in atTop, b * vol d (R+a) < c * vol d R := by
  have hzero : Tendsto (fun R : ℝ => a/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht : Tendsto (fun R : ℝ => (1+a/R)^d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hzero).pow d
  have hg : 1 < c/b := (one_lt_div hb).mpr hlt
  filter_upwards [eventually_gt_atTop (0 : ℝ),ht.eventually (gt_mem_nhds hg)] with R hR h
  have hv : 0 < vol d R :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Space d) hR).ne' measure_ball_lt_top.ne
  have hf : vol d (R+a) = (1+a/R)^d * vol d R := by
    unfold vol
    rw [window_factor d ha hR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hf, ← mul_assoc, mul_comm b]
  exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hb).mp h) hv

theorem patch_padding (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ R : ℝ in atTop,
      1 / Real.sqrt 2 * vol d (R+r+r+2*(d:ℝ)*r) < 4/5 * vol d R := by
  have hgap : (1 : ℝ) / Real.sqrt 2 < 4/5 := by
    have ht : (5 : ℝ)/4 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    exact (div_lt_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr (by linarith)
  simpa only [add_assoc] using
    volume_padding d (r+r+2*(d:ℝ)*r) (by positivity) (by positivity) hgap

#print axioms volume_padding
#print axioms patch_padding

end Sharpness.Packing
