import LpoMultiply
import LpoCompact
import LpoAttain

/-! The continuous integrable program has a minimum equal to the radial Schwartz infimum. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

theorem Test.bound (hf : Test r f) (hr : 0 < r) :
    LP d r * (𝓕 f 0).re ≤ (f 0).re := by
  let cost (η : ℝ) := (𝓕 f 0).re - η * (∫ x, ‖f x‖)
  have hlim : Tendsto cost (𝓝[>] 0) (𝓝 (𝓕 f 0).re) := by
    have hc : Continuous cost := by unfold cost; fun_prop
    simpa only [cost,zero_mul,sub_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  refine le_of_tendsto (hlim.const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (lt_mem_nhds hf.pos)]
    with η hη hpos
  obtain ⟨B,_,u,hu,hu0,hp,hc⟩ := broad_cutoff d hr (show 0 < η from hη)
  have hm := dc_price hf hη u hu hu0 hp hc
  have ht := product_test hf hu hp (lt_of_lt_of_le hpos hm)
  have hb := compact_test hr ht (product_outside hu hp f)
  rw [Complex.mul_re,hu0,mul_one,hu.real,mul_zero,sub_zero] at hb
  exact (mul_le_mul_of_nonneg_left hm (lp_pos d hr).le).trans hb

theorem minimum (hd : 0 < d) (hr : 0 < r) :
    IsLeast (quotients d r) (LP d r) := by
  refine ⟨attained hd hr,?_⟩
  rintro x ⟨f,hf,rfl⟩
  exact (le_div_iff₀ hf.pos).mpr (hf.bound hr)

theorem optimum_eq_lp (hd : 0 < d) (hr : 0 < r) :
    optimum d r = LP d r := (minimum hd hr).csInf_eq

#print axioms Test.bound
#print axioms minimum
#print axioms optimum_eq_lp

end Sharpness.Packing.Extension
