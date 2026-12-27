import Sharpness.CEFixedScale
import Sharpness.CEContactDensity
import Sharpness.CEBoth

/-! A canonical length scale for each dimension. -/
set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing

def unitRadius (d : ℕ) : ℝ := (LP d 1) ^ ((d : ℝ)⁻¹)

theorem unitRadius_pos (d : ℕ) : 0 < unitRadius d :=
  Real.rpow_pos_of_pos (lp_pos d one_pos) _

theorem unitRadius_pow (d : ℕ) (hd : 0 < d) :
    unitRadius d ^ d = LP d 1 :=
  Real.rpow_inv_natCast_pow (lp_pos d one_pos).le hd.ne'

theorem lp_unit (d : ℕ) (hd : 0 < d) : LP d (unitRadius d) = 1 := by
  rw [lp_scale d 1 _ one_pos (unitRadius_pos d), one_div, inv_pow, unitRadius_pow d hd,
    inv_mul_cancel₀ (lp_pos d one_pos).ne']

theorem lp_eq_pow (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    LP d r = (unitRadius d / r)^d := by
  rw [lp_scale d (unitRadius d) _ (unitRadius_pos d) hr, lp_unit d hd, mul_one]

theorem unique_unit (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    LP d r = 1 ↔ r = unitRadius d := by
  refine ⟨fun he => ?_,fun he => he.symm ▸ lp_unit d hd⟩
  rcases lt_trichotomy r (unitRadius d) with h | h | h
  · have hlt := lp_strict_anti hd hr h
    rw [he, lp_unit d hd] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact h
  · have hlt := lp_strict_anti hd (unitRadius_pos d) h
    rw [he, lp_unit d hd] at hlt
    exact (lt_irrefl _ hlt).elim

theorem sharp_iff_unit (d : ℕ) (hd : 0 < d) (r : ℝ) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔ density d (unitRadius d) = 1 := by
  rw [← ENNReal.ofReal_one, ← lp_unit d hd]
  exact ⟨equality_scale d r _ hr (unitRadius_pos d),
    equality_scale d _ r (unitRadius_pos d) hr⟩

#print axioms unitRadius_pos
#print axioms unitRadius_pow
#print axioms lp_unit
#print axioms lp_eq_pow
#print axioms unique_unit
#print axioms sharp_iff_unit

end Sharpness.Packing
