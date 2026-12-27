import Sharpness.JetWitness
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The discriminant in the ring of integer power series

Relate finite convolution to Mathlib power series and prove divisibility
of every coefficient of E₄³ − E₆² by 1728. This allows elimination of
all shifted tests from the assumptions of the normalized jet criterion.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Sharpness.JetRank

open Finset PowerSeries

abbrev ZSeries := PowerSeries ℤ

theorem range_sum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

theorem series_mul (f g : Series) :
    PowerSeries.mk (mul f g) = PowerSeries.mk f * PowerSeries.mk g := by
  apply PowerSeries.ext
  intro i
  rw [coeff_mk, mul, range_sum, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]

theorem series_pow (f : Series) (a : ℕ) :
    PowerSeries.mk (pow f a) = (PowerSeries.mk f)^a := by
  induction a with
  | zero =>
    rw [pow_zero]
    exact PowerSeries.ext (fun i => by rw [coeff_mk, pow, coeff_one])
  | succ a ih => rw [pow, series_mul, ih, pow_succ']

def sigma (p : ℕ) : Series
  | 0 => 0
  | n+1 => ((List.range (n+2)).map fun d =>
      if 0 < d ∧ (n+1) % d = 0 then (d:ℤ)^p else 0).sum

theorem coeff_num (a : ℕ) [a.AtLeastTwo] (f : ZSeries) (i : ℕ) :
    coeff i (OfNat.ofNat a * f) = (OfNat.ofNat a : ℤ) * coeff i f := by
  simp

theorem e4_formula :
    PowerSeries.mk e4 = 1 + 240 * PowerSeries.mk (sigma 3) := by
  apply PowerSeries.ext
  intro i
  rw [coeff_mk, map_add, coeff_one, coeff_num, coeff_mk]
  cases i <;> simp [e4, eisenstein, sigma]

theorem e6_formula :
    PowerSeries.mk e6 = 1 - 504 * PowerSeries.mk (sigma 5) := by
  apply PowerSeries.ext
  intro i
  rw [coeff_mk, map_sub, coeff_one, coeff_num, coeff_mk]
  cases i <;> simp [e6, eisenstein, sigma]

theorem residues : ∀ x : ZMod 12, 5*x^3 + 7*x^5 = 0 := by decide +kernel

theorem sigma_dvd (n : ℕ) : (12 : ℤ) ∣ 5 * sigma 3 n + 7 * sigma 5 n := by
  cases n with
  | zero => simp [sigma]
  | succ n =>
    rw [sigma, sigma, range_sum, range_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.dvd_sum
    intro d _
    split
    · have h := residues (d : ZMod 12)
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
      push_cast
      exact h
    · simp

def quotient (n : ℕ) : ℤ := (5*sigma 3 n + 7*sigma 5 n) / 12

theorem divide12 :
    12 * PowerSeries.mk quotient =
      5 * PowerSeries.mk (sigma 3) + 7 * PowerSeries.mk (sigma 5) := by
  apply PowerSeries.ext
  intro i
  rw [map_add, coeff_num, coeff_num, coeff_num, coeff_mk, coeff_mk, coeff_mk]
  exact Int.mul_ediv_cancel' (sigma_dvd i)

noncomputable def delta : ZSeries :=
  PowerSeries.mk quotient + 100 * (PowerSeries.mk (sigma 3))^2 +
  8000 * (PowerSeries.mk (sigma 3))^3 - 147 * (PowerSeries.mk (sigma 5))^2

theorem delta_identity :
    1728 * delta = (PowerSeries.mk e4)^3 - (PowerSeries.mk e6)^2 := by
  rw [e4_formula, e6_formula]
  unfold delta
  linear_combination 144 * divide12

theorem disc_coeff (n : ℕ) : disc n = coeff n delta := by
  have h := congrArg (coeff n) delta_identity
  rw [coeff_num, map_sub, ← series_pow, ← series_pow, coeff_mk, coeff_mk] at h
  unfold disc
  rw [← h, Int.mul_ediv_cancel_left _ (by decide)]

theorem disc_identity :
    1728 * PowerSeries.mk disc = (PowerSeries.mk e4)^3 - (PowerSeries.mk e6)^2 := by
  have h : PowerSeries.mk disc = delta :=
    PowerSeries.ext (fun i => (coeff_mk _ _).trans (disc_coeff i))
  rw [h, delta_identity]

#print axioms delta_identity
#print axioms disc_coeff
#print axioms disc_identity
#print axioms range_sum
#print axioms series_mul
#print axioms series_pow
#print axioms coeff_num
#print axioms e4_formula
#print axioms e6_formula
#print axioms residues
#print axioms sigma_dvd
#print axioms divide12

end Sharpness.JetRank
