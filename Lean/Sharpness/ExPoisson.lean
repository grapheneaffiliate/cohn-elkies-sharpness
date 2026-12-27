import Sharpness.CEPoisson
import Sharpness.CEGaussian
import Sharpness.CEWindow

/-!
# Poisson summation for Schwartz functions on integral unimodular lattices

Uniform convergence on bounded sets follows from polynomial decay
and convergence of the inverse power series past the rank.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Metric Filter
open scoped SchwartzMap FourierTransform
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} (L : Submodule ℤ (Space d)) [DiscreteTopology L]

theorem schwartz_lattice_majorant (f : 𝓢(Space d, ℂ)) (R : ℝ) :
    ∃ M : L → ℝ, Summable M ∧ ∀ i : L, ∀ x ∈ closedBall (0 : Space d) R,
      ‖f ((i:Space d)+x)‖ ≤ M i := by
  let k := Module.finrank ℤ L + 1
  have hu : Summable (fun i : L => ((1+‖i‖)^k)⁻¹) := by
    apply Summable.of_norm_bounded_eventually
      (ZLattice.summable_norm_pow_inv L k (Nat.lt_succ_self _))
    filter_upwards [eventually_cofinite_ne (0:L)] with i hi
    have hp := norm_pos_iff.mpr hi
    rw [Real.norm_of_nonneg (by positivity), inv_pow]
    exact inv_anti₀ (pow_pos hp _) (pow_le_pow_left₀ hp.le (le_add_of_nonneg_left zero_le_one) _)
  let B : ℝ := 2^k * (Finset.Iic ((k,0) : ℕ × ℕ)).sup
    (fun p => SchwartzMap.seminorm ℝ p.1 p.2) f
  have hB (y : Space d) : (1+‖y‖)^k * ‖f y‖ ≤ B := by
    simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,0))
      (le_refl k) (le_refl 0) f y
  refine ⟨_,hu.mul_left ((1+R)^k * B),?_⟩
  intro i x hx
  have hx' : ‖x‖ ≤ R := by simpa using hx
  have hr := (norm_nonneg _).trans hx'
  have htri : ‖(i:Space d)‖ ≤ ‖(i:Space d)+x‖ + R := by
    simpa using (norm_sub_le ((i:Space d)+x) x).trans
      (add_le_add_right hx' ‖(i:Space d)+x‖)
  have hl : 1+‖i‖ ≤ (1+R)*(1+‖(i:Space d)+x‖) := by
    rw [Submodule.norm_coe] at htri
    nlinarith only [htri,mul_nonneg hr (norm_nonneg ((i:Space d)+x))]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ ((1+R)*(1+‖(i:Space d)+x‖))^k * ‖f ((i:Space d)+x)‖ := by gcongr
    _ = (1+R)^k * ((1+‖(i:Space d)+x‖)^k * ‖f ((i:Space d)+x)‖) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB _) (by positivity)

theorem schwartz_lattice_summable (f : 𝓢(Space d, ℂ)) :
    Summable (fun i : L => f (i:Space d)) := by
  obtain ⟨M,hM,h⟩ := schwartz_lattice_majorant L f 0
  exact Summable.of_norm_bounded hM fun i => by simpa using h i 0 (by simp)

theorem schwartz_periodization_continuous (f : 𝓢(Space d, ℂ)) :
    Continuous (fun x : Space d => ∑' i : L, f ((i:Space d)+x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨M,hM,h⟩ := schwartz_lattice_majorant L f (‖x‖+1)
  have hc : ContinuousOn (fun x : Space d => ∑' i : L, f ((i:Space d)+x))
      (closedBall (0 : Space d) (‖x‖+1)) :=
    continuousOn_tsum (f := fun (i : L) (x : Space d) => f ((i:Space d)+x))
      (fun i => (f.continuous.comp (continuous_const.add continuous_id)).continuousOn) hM h
  exact hc.continuousAt (closedBall_mem_nhds_of_mem (by simp))

variable [IsZLattice ℝ L]

theorem schwartz_poisson_shift (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (f : 𝓢(Space d, ℂ)) (x : Space d) :
    (∑' i : L, f ((i:Space d)+x)) =
      ∑' i : L, 𝓕 f (i:Space d) * phase (-(i:Space d)) x := by
  rw [SchwartzMap.fourier_coe]
  refine poisson_series L hi hv f.integrable (schwartz_periodization_continuous L f) ?_ ?_ x
  · intro j y
    have h := (Equiv.addRight j).tsum_eq (fun i : L => f ((i:Space d)+y))
    simpa only [Equiv.coe_addRight, Submodule.coe_add, add_assoc] using h
  · rw [← SchwartzMap.fourier_coe]
    exact schwartz_lattice_summable L _

theorem schwartz_poisson (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (f : 𝓢(Space d, ℂ)) :
    HasSum (fun i : L => f (i:Space d)) (∑' i : L, 𝓕 f (i:Space d)) := by
  apply (schwartz_lattice_summable L f).hasSum_iff.mpr
  simpa only [add_zero,phase,inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,mul_one] using schwartz_poisson_shift L hi hv f 0

theorem schwartz_poisson_re (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (f : 𝓢(Space d, ℂ)) :
    HasSum (fun i : L => (f (i:Space d)).re - (𝓕 f (i:Space d)).re) 0 := by
  have h := (Complex.hasSum_re (schwartz_poisson L hi hv f)).sub
    (Complex.hasSum_re (schwartz_lattice_summable L (𝓕 f)).hasSum)
  rwa [sub_self] at h

#print axioms schwartz_lattice_majorant
#print axioms schwartz_lattice_summable
#print axioms schwartz_periodization_continuous
#print axioms schwartz_poisson_shift
#print axioms schwartz_poisson
#print axioms schwartz_poisson_re

end Sharpness.Packing
