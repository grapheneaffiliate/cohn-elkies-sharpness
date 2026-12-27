import Sharpness.ThetaShift
import Sharpness.ThetaGaussianBase

/-!
# Four-dimensional Gaussian transformations

The shifted and unshifted series use the same lattice and the same
Fourier convention. The Jacobian is the square of −iz in dimension four.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Complex
open scoped FourierTransform Real
noncomputable section
namespace Sharpness.ThetaGaussian
open ThetaFour Packing ThetaPhase

variable {z : ℂ}

private def kernel (z : ℂ) (x : Space 4) : ℂ :=
  Complex.exp (π * I * z * ((‖x‖^2:ℝ):ℂ))

private theorem term_eq (b : Bool) (x : Z4) (z : ℂ) {v : Space 4}
    (h : ‖v‖^2 = (blockWeight b x:ℝ)) : term b z x = kernel z v := by
  rw [kernel,h, Complex.ofReal_natCast]
  rfl

private theorem lattice_sum (hz : 0 < z.im) (L : Submodule ℤ (Space 4))
    [DiscreteTopology L] (v : Space 4) :
    Summable (fun i : L => kernel z ((i:Space 4)+v)) := by
  have hp : 0 < (-(π * I * z) : ℂ).re := by
    simp only [neg_re,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
    simpa using mul_pos Real.pi_pos hz
  refine (gaussian_shift_summable L _ hp v).congr ?_
  intro i
  rw [kernel,gaussian, Complex.ofReal_pow, neg_neg]

theorem A_summable (hz : 0 < z.im) : Summable (term false z) := by
  obtain ⟨L,_,_,E,_,_,_,hx⟩ := ThetaShift.one_lattice
  refine (E.summable_iff.mpr (lattice_sum hz L 0)).congr ?_
  intro x
  rw [Function.comp_apply,add_zero,term_eq _ _ _ (hx x).1]

theorem B_summable (hz : 0 < z.im) :
    Summable (fun x => (blockSign true x : ℂ) * term false z x) := by
  obtain ⟨L,_,_,E,v,_,_,hx⟩ := ThetaShift.one_lattice
  refine Summable.of_norm_bounded (A_summable hz).norm ?_
  intro x
  rw [norm_mul, ← (hx x).2.2]
  simp [Packing.phase,Complex.norm_exp]

theorem C_summable (hz : 0 < z.im) : Summable (term true z) := by
  obtain ⟨L,_,_,E,v,_,_,hx⟩ := ThetaShift.one_lattice
  refine (E.summable_iff.mpr (lattice_sum hz L v)).congr ?_
  intro x
  rw [Function.comp_apply,term_eq _ _ _ (hx x).2.1]

#print axioms A_summable
#print axioms B_summable
#print axioms C_summable

private theorem inversion (hz : 0 < z.im) (L : Submodule ℤ (Space 4))
    [DiscreteTopology L] [IsZLattice ℝ L] (hi : IntegralHull L)
    (hv : ZLattice.covolume L volume = 1) (v : Space 4) :
    (∑' i : L, kernel (-1 / z) ((i:Space 4)+v)) =
      -z^2 * ∑' i : L, Packing.phase (-(i:Space 4)) v * kernel z (i:Space 4) := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  let b : ℂ := π * I / z
  have hb : 0 < b.re := by
    simp only [b, div_re, mul_re, mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im,
      mul_zero, mul_one, zero_mul, sub_zero, zero_div, zero_add, add_zero]
    exact div_pos (mul_pos Real.pi_pos hz) (normSq_pos.mpr hz')
  have hk : (π : ℂ) / b = -I * z := by
    rw [div_eq_iff (show b ≠ 0 from fun h => by simp [h] at hb)]
    dsimp [b]
    field_simp
    ring_nf
    simp [I_sq]
  have hk' : ((π : ℂ) / b)^((Module.finrank ℝ (Space 4) : ℂ)/2) = -z^2 := by
    have he : (Module.finrank ℝ (Space 4) : ℂ)/2 = ((2:ℕ) : ℂ) := by
      rw [show Module.finrank ℝ (Space 4) = 4 by simp [Space]]
      norm_num
    rw [hk, he, cpow_natCast, mul_pow, neg_sq, I_sq, neg_one_mul]
  have hf (y : Space 4) :
      𝓕 (gaussian b : Space 4 → ℂ) y = -z^2 * kernel z y := by
    unfold gaussian kernel
    rw [fourier_gaussian_innerProductSpace hb, hk', ofReal_pow]
    congr 2
    calc
      _ = -((π : ℂ) / b) * π * ‖y‖ ^ 2 := by ring
      _ = _ := by rw [hk]; ring
  calc
    _ = ∑' i : L, gaussian b ((i:Space 4)+v) := by
      apply tsum_congr
      intro i
      rw [kernel,gaussian,ofReal_pow]
      congr 1
      dsimp [b]
      ring
    _ = _ := poisson_series L hi hv (Packing.gaussian_integrable 4 b hb)
      (gaussian_periodization_continuous L b hb) (gaussian_periodization_periodic L b)
      (gaussian_fourier_summable L b hb) v
    _ = _ := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      rw [hf]
      ring

theorem A_inv (hz : 0 < z.im) : A (-1 / z) = -z^2 * A z := by
  obtain ⟨L,_,_,E,_,hi,hv,hx⟩ := ThetaShift.one_lattice
  have hh := inversion hz L hi hv 0
  rw [← E.tsum_eq,← E.tsum_eq (fun i : L => Packing.phase (-(i:Space 4)) 0 * kernel z (i:Space 4))] at hh
  have he (x : Z4) (w : ℂ) : kernel w (E x : Space 4) = term false w x :=
    (term_eq _ _ _ (hx x).1).symm
  simpa only [A, Function.comp_apply,add_zero,he,Packing.phase,inner_zero_right,
    mul_zero,ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using hh

theorem C_inv (hz : 0 < z.im) : C (-1 / z) = -z^2 * B z := by
  obtain ⟨L,_,_,E,v,hi,hv,hx⟩ := ThetaShift.one_lattice
  have hh := inversion hz L hi hv v
  rw [← E.tsum_eq,← E.tsum_eq (fun i : L => Packing.phase (-(i:Space 4)) v * kernel z (i:Space 4))] at hh
  have he (x : Z4) : kernel (-1/z) ((E x:Space 4)+v) = term true (-1/z) x :=
    (term_eq _ _ _ (hx x).2.1).symm
  have he' (x : Z4) : kernel z (E x : Space 4) = term false z x :=
    (term_eq _ _ _ (hx x).1).symm
  simpa only [B,C,Function.comp_apply,he,he',fun x => (hx x).2.2] using hh

#print axioms A_inv
#print axioms C_inv
end Sharpness.ThetaGaussian
