import EightAndTwentyFour

/-!
# The LP cutoff in every positive dimension divisible by eight

This inequality uses no packing, lattice, or hypothesis on attainment.
The power in the final expression is the integer d / 2.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Sharpness.Packing

variable {d : ℕ} {r : ℝ}

theorem cutoff_strict (hd : 0 < d) (hm : 8 ∣ d) (h₈ : d ≠ 8) (h₂₄ : d ≠ 24) :
    1 < LP d (radius d) := by
  by_cases h : d = 16
  · subst d
    exact Li.sixteen_strict
  by_cases hl : 1000 ≤ d
  · exact strict_large hl (even_iff_two_dvd.mpr (by omega))
  exact finite_strict hm (by omega) (by omega)

theorem cutoff_value (hd : 0 < d) (hm : 8 ∣ d) :
    1 ≤ LP d (radius d) ∧ (LP d (radius d) = 1 ↔ d = 8 ∨ d = 24) := by
  by_cases h : d = 8 ∨ d = 24
  · have he := (MagicBridge.units h).1
    exact ⟨he.ge,iff_of_true he h⟩
  obtain ⟨ha,hb⟩ := not_or.mp h
  have hs := cutoff_strict hd hm ha hb
  exact ⟨hs.le,iff_of_false hs.ne' h⟩

theorem cutoff_power (hm : 8 ∣ d) (r : ℝ) :
    (radius d / r)^d = (2 * ((d/24 + 1 : ℕ) : ℝ) / r^2)^(d/2) := by
  rw [← radius_sq,← div_pow,← pow_mul,show 2*(d/2) = d by omega]

/-- Theorem 7.1 with the separation and the power fully expanded. -/
theorem independent_bound (d : ℕ) (hd : 0 < d) (hm : 8 ∣ d) (r : ℝ) (hr : 0 < r) :
    (2 * ((d/24+1 : ℕ) : ℝ) / r^2)^(d/2) ≤ LP d r ∧
    (LP d r = (2 * ((d/24+1 : ℕ) : ℝ) / r^2)^(d/2) ↔ d = 8 ∨ d = 24) := by
  rw [← cutoff_power hm r, lp_scale d (radius d) r (radius_pos d) hr]
  obtain ⟨hl,he⟩ := cutoff_value hd hm
  have hp := pow_pos (div_pos (radius_pos d) hr) d
  exact ⟨le_mul_of_one_le_right hp.le hl, by rw [mul_eq_left₀ hp.ne',he]⟩

theorem equality_iff_finite (hd : 3 ≤ d) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔ Patches d (unitRadius d) :=
  (eight_and_twenty_four d hd r hr).trans (patches_iff_dimensions (by omega)).symm

theorem equality_iff_even (hd : 3 ≤ d) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔ EvenCertificate d (unitRadius d) :=
  (equality_iff_finite hd hr).trans (patches_iff_lattice (by omega))

theorem equality_iff_energy (hd : 3 ≤ d) (hr : 0 < r) :
    density d r = ENNReal.ofReal (LP d r) ↔ SmallEnergy d (unitRadius d) :=
  (equality_iff_finite hd hr).trans (patches_iff_energy (by omega))

theorem extraction (hd : 3 ≤ d) : Extraction d := by
  intro S hs hu _ _ _
  have hp : 0 < d := by omega
  have hpos := unitRadius_pos d
  have he := (unit_packing_iff d hp _ hpos).mpr ⟨S,hs,hu⟩
  exact (patches_iff_grid hp).mp ((equality_iff_finite hd hpos).mp he)

theorem cutoff_leech_witness : LP 24 2 = 1 := by
  simpa only [radius_twenty_four] using (MagicBridge.units (Or.inr (rfl : 24 = 24))).1

theorem cutoff_sixteen_witness : (1 : ℝ) < LP 16 (Real.sqrt 2) :=
  lt_of_lt_of_le (by norm_num) Li.sixteen_lower

#print axioms cutoff_strict
#print axioms cutoff_value
#print axioms cutoff_power
#print axioms independent_bound
#print axioms equality_iff_finite
#print axioms equality_iff_even
#print axioms equality_iff_energy
#print axioms extraction
#print axioms cutoff_leech_witness
#print axioms cutoff_sixteen_witness
end Sharpness.Packing
