import Sharpness.Packing
import Mathlib.Algebra.Module.ZLattice.Summable

/-! Absolute summability and uniform majorants for lattice Gaussian periodizations. -/

set_option autoImplicit false
set_option maxHeartbeats 230000
open MeasureTheory Filter Metric
open scoped FourierTransform Real
noncomputable section
namespace Sharpness.Packing
open ThetaPhase
variable {d : ℕ}
variable (L : Submodule ℤ (Space d)) [DiscreteTopology L]

theorem gaussian_lattice_real (a : ℝ) (ha : 0 < a) :
    Summable (fun i : L => Real.exp (-(a * ‖(i : Space d)‖^2))) := by
  let k := Module.finrank ℤ L + 1
  have hk : Module.finrank ℤ L < 2*k := by unfold k; omega
  have hs := (ZLattice.summable_norm_pow_inv L _ hk).mul_left
    ((k.factorial : ℝ)/a^k)
  refine Summable.of_norm_bounded_eventually hs ?_
  filter_upwards [eventually_cofinite_ne (0:L)] with i hi
  have hi' : 0 < ‖i‖ := norm_pos_iff.mpr hi
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  rw [Submodule.norm_coe, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
  calc
    _ ≤ ((a*‖i‖^2)^k / (k.factorial:ℝ))⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
        (Real.pow_div_factorial_le_exp _ (by positivity) _)
    _ = _ := by rw [mul_pow, inv_pow, pow_mul, inv_div]; field_simp

theorem gaussian_abs (b : ℂ) (x : Space d) :
    ‖gaussian b x‖ = Real.exp (-(b.re * ‖x‖^2)) := by
  rw [gaussian, Complex.norm_exp, ← Complex.ofReal_pow]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re, neg_mul]

theorem gaussian_summable (b : ℂ) (hb : 0 < b.re) :
    Summable (fun i : L => gaussian b (i : Space d)) :=
  Summable.of_norm_bounded (gaussian_lattice_real L b.re hb)
    (fun _ => (gaussian_abs _ _).le)

theorem gaussian_fourier_summable (b : ℂ) (hb : 0 < b.re) :
    Summable (fun i : L => 𝓕 (gaussian b : Space d → ℂ) (i : Space d)) := by
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have hp : 0 < (((π : ℂ)^2)/b).re := by
    rw [← Complex.ofReal_pow, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos (pow_pos Real.pi_pos _) hb) (Complex.normSq_pos.mpr hb')
  refine ((gaussian_summable L _ hp).mul_left
    (((π : ℂ)/b)^((Module.finrank ℝ (Space d) : ℂ)/2))).congr ?_
  intro i
  unfold gaussian
  rw [fourier_gaussian_innerProductSpace hb]
  congr 2
  ring

#print axioms gaussian_lattice_real
#print axioms gaussian_abs
#print axioms gaussian_summable
#print axioms gaussian_fourier_summable

theorem gaussian_integrable (d : ℕ) (b : ℂ) (hb : 0 < b.re) :
    Integrable (gaussian b : Space d → ℂ) := by
  change Integrable (fun x : Space d => gaussian b x)
  simpa only [zero_mul, add_zero, gaussian] using
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : Space d)

theorem gaussian_majorant (b : ℂ) (hb : 0 < b.re) (R : ℝ) :
    ∃ M : L → ℝ, Summable M ∧ ∀ i : L, ∀ x ∈ closedBall (0 : Space d) R,
      ‖gaussian b ((i:Space d)+x)‖ ≤ M i := by
  refine ⟨_,(gaussian_lattice_real L (b.re/2) (half_pos hb)).mul_left
    (Real.exp (b.re * R^2)),?_⟩
  intro i x hx
  have hx' : ‖x‖ ≤ R := by simpa using hx
  have ht : ‖(i:Space d)‖ ≤ ‖(i:Space d)+x‖ + R := by
    simpa using (norm_sub_le ((i:Space d)+x) x).trans
      (add_le_add_right hx' ‖(i:Space d)+x‖)
  have hsq : ‖(i:Space d)‖^2 ≤ (‖(i:Space d)+x‖ + R)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ht 2
  have h : ‖(i:Space d)‖^2 ≤ 2*(‖(i:Space d)+x‖^2 + R^2) := by
    nlinarith only [hsq, sq_nonneg (‖(i:Space d)+x‖ - R)]
  rw [gaussian_abs, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h hb.le]

theorem gaussian_shift_summable (b : ℂ) (hb : 0 < b.re) (x : Space d) :
    Summable (fun i : L => gaussian b ((i:Space d)+x)) := by
  obtain ⟨M,hM,h⟩ := gaussian_majorant L b hb ‖x‖
  exact Summable.of_norm_bounded hM fun i => h i x (by simp)

theorem gaussian_periodization_continuous (b : ℂ) (hb : 0 < b.re) :
    Continuous (fun x : Space d => ∑' i : L, gaussian b ((i:Space d)+x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨M,hM,h⟩ := gaussian_majorant L b hb (‖x‖ + 1)
  have hshift (i : L) : Continuous (fun x : Space d => gaussian b ((i:Space d)+x)) := by
    have h1 : Continuous (fun x : Space d => (i:Space d)+x) :=
      continuous_const.add continuous_id
    exact Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp h1.norm).pow 2))
  have hc : ContinuousOn (fun x : Space d => ∑' i : L, gaussian b ((i:Space d)+x))
      (closedBall (0 : Space d) (‖x‖+1)) :=
    continuousOn_tsum (f := fun (i : L) (x : Space d) => gaussian b ((i:Space d)+x))
      (fun i => (hshift i).continuousOn) hM h
  exact hc.continuousAt (closedBall_mem_nhds_of_mem (by simp))

omit [DiscreteTopology L] in
theorem gaussian_periodization_periodic (b : ℂ) (j : L) (x : Space d) :
    (∑' i : L, gaussian b ((i:Space d)+((j:Space d)+x))) =
      ∑' i : L, gaussian b ((i:Space d)+x) := by
  have h : (∑' i : L, gaussian b (((i+j:L):Space d)+x)) =
      ∑' i : L, gaussian b ((i:Space d)+x) :=
    (Equiv.addRight j).tsum_eq (fun i : L => gaussian b ((i:Space d)+x))
  simp only [Submodule.coe_add, add_assoc] at h
  exact h

#print axioms gaussian_integrable
#print axioms gaussian_majorant
#print axioms gaussian_shift_summable
#print axioms gaussian_periodization_continuous
#print axioms gaussian_periodization_periodic

end Sharpness.Packing
