import RgdCount

/-! An enlargement of the window by a fixed radius does not change a limiting upper volume fraction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Volume
open HalfMass Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


def ratio (d : ℕ) (A : ℝ → ℝ≥0∞) (R : ℝ) : ℝ≥0∞ :=
  A R / volume (ball (0 : Space d) R)

def value (d : ℕ) (A : ℝ → ℝ≥0∞) := limsup (ratio d A) atTop

theorem enlarged (d : ℕ) {A B : ℝ → ℝ≥0∞} (ha : 0 < a)
    (hab : ∀ R : ℝ, 0 < R → A R ≤ B (R+a)) (hb : 1 < b) :
    value d A ≤ ENNReal.ofReal b * value d B := by
  have hzero : Tendsto (fun R : ℝ => a/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht : Tendsto (fun R : ℝ => (1+a/R)^d) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hzero).pow d
  have hmap : map (fun R : ℝ => R+a) atTop = atTop := (OrderIso.addRight a).map_atTop
  unfold value
  conv_rhs => rw [← hmap,← limsup_comp,← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds hb)] with R hR h
  let k := ENNReal.ofReal ((1+a/R)^d)
  have hk : 0 < k := ENNReal.ofReal_pos.mpr (by positivity)
  have hl : k ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal h.le
  change A R / volume (ball (0 : Space d) R) ≤ ENNReal.ofReal b *
    (B (R+a) / volume (ball (0 : Space d) (R+a)))
  rw [window_factor d ha hR]
  calc
    _ = k * A R / (k * volume (ball (0 : Space d) R)) :=
      (ENNReal.mul_div_mul_left _ _ hk.ne' ENNReal.ofReal_ne_top).symm
    _ ≤ (ENNReal.ofReal b * B (R+a)) / (k * volume (ball (0 : Space d) R)) :=
      ENNReal.div_le_div_right (mul_le_mul' hl (hab R hR)) _
    _ = _ := by rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc]

theorem comparison (d : ℕ) {A B : ℝ → ℝ≥0∞} (ha : 0 < a)
    (hab : ∀ R : ℝ, 0 < R → A R ≤ B (R+a)) : value d A ≤ value d B := by
  have ht : Tendsto ENNReal.ofReal (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.continuousWithinAt (s := Set.Ioi 1) (x := (1 : ℝ))).tendsto
  have hm := ENNReal.Tendsto.mul_const (b := value d B) ht (Or.inl one_ne_zero)
  rw [one_mul] at hm
  exact ge_of_tendsto hm (eventually_mem_nhdsWithin.mono fun _ h => enlarged d ha hab h)


#print axioms enlarged
#print axioms comparison
end Sharpness.Packing.Volume
