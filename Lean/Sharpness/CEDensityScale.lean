import Sharpness.Packing

/-!
# Density under positive dilations

The dilation is a bijection on every counting window and an order
isomorphism on its radius. Both the upper limit and the supremum
over all separated sets are taken in the extended nonnegative reals.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter MeasureTheory Metric
open scoped Pointwise
namespace Sharpness.Packing

theorem separated_scale {d : ℕ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {S : Set (Space d)} (hS : Separated r S) : Separated s ((s/r) • S) := by
  have hp := div_pos hs hr
  change Set.Pairwise ((fun x : Space d => (s/r) • x) '' S) _
  apply Set.Pairwise.image
  intro x hx y hy hxy
  change s ≤ dist ((s/r) • x) ((s/r) • y)
  rw [dist_smul₀, Real.norm_of_nonneg hp.le]
  exact (div_mul_cancel₀ s hr.ne').symm.trans_le (mul_le_mul_of_nonneg_left (hS hx hy hxy) hp.le)

theorem upper_scale {d : ℕ} (S : Set (Space d)) {a : ℝ} (ha : 0 < a) :
    upper (a • S) = ENNReal.ofReal ((a^d)⁻¹) * upper S := by
  have hd : Module.finrank ℝ (Space d) = d := by simp [Space]
  have hi : Function.Injective (fun x : Space d => a • x) := (HalfMass.scale ha).injective
  have hmap : map (fun t : ℝ => a*t) atTop = atTop := (OrderIso.mulLeft₀ a ha).map_atTop
  unfold upper
  conv_lhs => rw [← hmap, ← limsup_comp]
  rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  apply limsup_congr
  filter_upwards with T
  have hb : ball (0 : Space d) (a*T) = a • ball (0 : Space d) T := by
    rw [smul_ball ha.ne', smul_zero, Real.norm_of_nonneg ha.le]
  have he : ((a • S) ∩ (a • ball (0 : Space d) T)).encard =
      (S ∩ ball (0 : Space d) T).encard := by
    rw [← hi.encard_image (S ∩ ball (0 : Space d) T), Set.image_inter hi]
    rfl
  have hpos : 0 < ENNReal.ofReal (a^d) := ENNReal.ofReal_pos.mpr (pow_pos ha d)
  rw [Function.comp_apply, hb, he, Measure.addHaar_smul_of_nonneg volume ha.le, hd,
    ENNReal.ofReal_inv_of_pos (pow_pos ha d), div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hpos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_left_comm]

theorem density_scale_le (d : ℕ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ENNReal.ofReal ((r/s)^d) * density d r ≤ density d s := by
  unfold density
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun S => iSup_le fun hS => ?_
  have he := upper_scale S (div_pos hs hr)
  rw [← inv_pow, inv_div] at he
  rw [← he]
  exact le_iSup_of_le ((s/r) • S) (le_iSup_of_le (separated_scale hr hs hS) le_rfl)

theorem density_scale (d : ℕ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    density d s = ENNReal.ofReal ((r/s)^d) * density d r := by
  apply le_antisymm _ (density_scale_le d r s hr hs)
  have h := mul_le_mul_right (density_scale_le d s r hs hr) (ENNReal.ofReal ((r/s)^d))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (pow_pos (div_pos hr hs) d).le,
    ← mul_pow, div_mul_div_cancel₀ hs.ne', div_self hr.ne', one_pow, ENNReal.ofReal_one, one_mul] at h


theorem density_scale_real (d : ℕ) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (density d s).toReal = (r/s)^d * (density d r).toReal := by
  rw [density_scale d r s hr hs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos (div_pos hr hs) d).le]

#print axioms density_scale_real
#print axioms separated_scale
#print axioms upper_scale
#print axioms density_scale_le
#print axioms density_scale

end Sharpness.Packing
