import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The theta phase in the lattice reduction

The two substitutions at i + 1 and (i + 1)/2 suffice. The starting
point is i, where a lattice theta series is a sum of positive reals.
We never divide by the theta value at an elliptic point of order three.
-/

set_option autoImplicit false

open Complex
open scoped Real

namespace Sharpness.ThetaPhase

theorem phase_iff (d : ℕ) : (-I) ^ ((d : ℂ) / 2) = 1 ↔ 8 ∣ d := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I, exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have h : (d : ℂ) = 8 * (-m : ℂ) := by
      apply mul_right_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero)
      calc
        _ = -4 * (-(π / 2 : ℂ) * I * ((d : ℂ) / 2)) := by ring
        _ = _ := by rw [hm]; ring
    have hz : (d : ℤ) = 8 * (-m) := by exact_mod_cast h
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨-(m : ℤ), ?_⟩
    push_cast
    ring

theorem phase_product (w : ℂ) :
    (((1 - I) / 2) ^ w) * ((1 - I) ^ w) = (-I) ^ w := by
  have h₁ : 0 < ((1 - I) / 2).re := by norm_num [Complex.div_re]
  have h₂ : 0 < (1 - I).re := by simp
  have h : ((1 - I) / 2).arg + (1 - I).arg ∈ Set.Ioc (-π) π := by
    constructor
    · linarith [neg_pi_div_two_lt_arg_iff.mpr (Or.inl h₁),
        neg_pi_div_two_lt_arg_iff.mpr (Or.inl h₂)]
    · linarith [arg_le_pi_div_two_iff.mpr (Or.inl h₁.le),
        arg_le_pi_div_two_iff.mpr (Or.inl h₂.le)]
  rw [← Complex.mul_cpow h]
  congr 1
  apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im]

theorem eight_dvd (d : ℕ) (θ : ℂ → ℂ) (hne : θ I ≠ 0)
    (hT : ∀ z : ℂ, 0 < z.im → θ (z + 1) = θ z)
    (hS : ∀ z : ℂ, 0 < z.im → θ (-1 / z) = (-I * z) ^ ((d : ℂ) / 2) * θ z) :
    8 ∣ d := by
  have hpos : 0 < (I + 1).im := by simp
  have hpos' : 0 < ((I + 1) / 2).im := by norm_num [Complex.div_im]
  have p : -1 / (I + 1) + 1 = (I + 1) / 2 := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have q : -1 / ((I + 1) / 2) + 1 = I := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have hmid := hT (-1 / (I + 1)) (by
    simpa using show 0 < (-1 / (I + 1) + 1).im from (by rw [p]; exact hpos'))
  have hend := hT (-1 / ((I + 1) / 2)) (by
    simpa using show 0 < (-1 / ((I + 1) / 2) + 1).im from (by rw [q]; simp))
  have a : -I * (I + 1) = 1 - I := by
    rw [mul_add, neg_mul, I_mul_I]; ring
  have b : -I * ((I + 1) / 2) = (1 - I) / 2 := by rw [← mul_div_assoc, a]
  rw [p, hS _ hpos, hT I (by simp), a] at hmid
  rw [q, hS _ hpos', b, hmid, ← mul_assoc, phase_product] at hend
  apply (phase_iff d).mp
  exact mul_right_cancel₀ hne (hend.symm.trans (one_mul _).symm)

/-- Nonzero orbit values exist exactly when the two local transformations
are compatible. This concerns these two substitutions only. -/
def Orbit (d : ℕ) (u v : ℂ) : Prop :=
  u ≠ 0 ∧ v = (1 - I) ^ ((d : ℂ) / 2) * u ∧
    u = ((1 - I) / 2) ^ ((d : ℂ) / 2) * v

theorem orbit_iff (d : ℕ) : (∃ u v, Orbit d u v) ↔ 8 ∣ d := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    rw [hv, ← mul_assoc, phase_product] at h
    exact (phase_iff d).mp (mul_right_cancel₀ hu (h.symm.trans (one_mul _).symm))
  · intro h
    refine ⟨1, (1 - I) ^ ((d : ℂ) / 2) * 1, one_ne_zero, rfl, ?_⟩
    rw [← mul_assoc, phase_product, (phase_iff d).mpr h, one_mul]

theorem orbit_eight : Orbit 8 1 (-4) := by
  have h : ((8 : ℕ) : ℂ) / 2 = ((4 : ℕ) : ℂ) := by norm_num
  unfold Orbit
  rw [h, cpow_natCast, cpow_natCast]
  refine ⟨one_ne_zero, ?_, ?_⟩ <;>
    apply Complex.ext <;> norm_num [pow_succ, div_re, div_im]

theorem orbit_twenty_four : Orbit 24 1 (-64) := by
  have h : ((24 : ℕ) : ℂ) / 2 = ((12 : ℕ) : ℂ) := by norm_num
  have h1 : (1-I)^4 = -4 := by
    apply Complex.ext <;> norm_num [pow_succ]
  have h2 : ((1-I)/2)^4 = -1/4 := by rw [div_pow, h1]; norm_num
  unfold Orbit
  rw [h, cpow_natCast, cpow_natCast, show (12:ℕ) = 4*3 by decide, pow_mul,
    h1, pow_mul, h2]
  exact ⟨one_ne_zero, by norm_num, by norm_num⟩

/-- A theta series indexed by squared lengths. -/
noncomputable def theta {ι : Type*} (L : ι → ℝ) (z : ℂ) : ℂ :=
  ∑' x, Complex.exp ((L x : ℂ) * π * I * z)

theorem theta_period {ι : Type*} (L : ι → ℝ)
    (heven : ∀ x, ∃ m : ℕ, L x = 2 * m) (z : ℂ) :
    theta L (z + 1) = theta L z := by
  apply tsum_congr
  intro x
  obtain ⟨m, hm⟩ := heven x
  rw [hm, mul_add, mul_one, Complex.exp_add]
  push_cast
  rw [show 2 * (m : ℂ) * π * I = m * (2 * π * I) by ring,
    Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

theorem theta_nonzero {ι : Type*} [Nonempty ι] (L : ι → ℝ)
    (hsum : Summable fun x => Real.exp (-π * L x)) : theta L I ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have he : theta L I = ((∑' x, Real.exp (-π * L x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro x
    rw [mul_assoc, I_mul_I, Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  rw [he]
  exact Complex.ofReal_ne_zero.mpr (hsum.tsum_pos (fun x => (Real.exp_pos _).le)
    i (Real.exp_pos _)).ne'

/-- Evenness supplies the translation identity. Summability on the imaginary
axis at i supplies nonvanishing. This step takes the Poisson identity as input. -/
theorem eight_dvd_of_series {ι : Type*} [Nonempty ι] (d : ℕ) (L : ι → ℝ)
    (heven : ∀ x, ∃ m : ℕ, L x = 2 * m)
    (hsum : Summable fun x => Real.exp (-π * L x))
    (hS : ∀ z : ℂ, 0 < z.im →
      theta L (-1 / z) = (-I * z) ^ ((d : ℂ) / 2) * theta L z) : 8 ∣ d :=
  eight_dvd d (theta L) (theta_nonzero L hsum) (fun z _ => theta_period L heven z) hS

open scoped FourierTransform
section Poisson

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Nonempty ι]

noncomputable def gaussian (b : ℂ) (x : V) : ℂ := exp (-b * ‖x‖ ^ 2)

/-- Here the lattice input is the self-dual Poisson identity only for
centered Gaussians, with actual convergence on the physical side. -/
def GaussianPoisson (X : ι → V) : Prop :=
  ∀ b : ℂ, 0 < b.re → HasSum (fun i => gaussian b (X i))
    (∑' i, 𝓕 (gaussian b : V → ℂ) (X i))

theorem eight_dvd_of_poisson (X : ι → V)
    (heven : ∀ i, ∃ m : ℕ, ‖X i‖ ^ 2 = 2 * m)
    (hP : GaussianPoisson X) : 8 ∣ Module.finrank ℝ V := by
  refine eight_dvd_of_series _ (fun i => ‖X i‖ ^ 2) heven ?_ ?_
  · apply Complex.summable_ofReal.mp
    simpa [gaussian, ofReal_exp] using
      (hP π (by simpa using Real.pi_pos)).summable
  intro z hz
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  let b : ℂ := π * I / z
  have hb : 0 < b.re := by
    simp only [b, div_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      mul_zero, mul_one, zero_mul, sub_zero, zero_div, zero_add, add_zero]
    exact div_pos (mul_pos Real.pi_pos hz) (normSq_pos.mpr hz')
  have hk : (π : ℂ) / b = -I * z := by
    rw [div_eq_iff (show b ≠ 0 from fun h => by simp [h] at hb)]
    dsimp [b]
    field_simp
    ring_nf
    simp [I_sq]
  calc
    _ = ∑' i, gaussian b (X i) := by
      apply tsum_congr
      intro i
      unfold gaussian
      rw [ofReal_pow]
      congr 1
      dsimp [b]
      ring
    _ = _ := (hP _ hb).tsum_eq
    _ = _ := by
      unfold theta
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      unfold gaussian
      rw [fourier_gaussian_innerProductSpace hb, hk, ofReal_pow]
      congr 2
      calc
        _ = -((π : ℂ) / b) * π * ‖X i‖ ^ 2 := by ring
        _ = _ := by rw [hk]; ring

#print axioms eight_dvd_of_poisson

end Poisson

#print axioms orbit_iff
#print axioms orbit_eight
#print axioms orbit_twenty_four
#print axioms theta_period
#print axioms theta_nonzero
#print axioms eight_dvd_of_series
#print axioms phase_iff
#print axioms phase_product
#print axioms eight_dvd

end Sharpness.ThetaPhase
