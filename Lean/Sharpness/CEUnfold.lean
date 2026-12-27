import Sharpness.CEEnergy
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Unfolding the Fourier coefficients of lattice periodization

Integrability alone controls the exchange via the unfolded integral of
the norm. The frequency need only pair integrally with the lattice.
-/

set_option autoImplicit false
open MeasureTheory
open scoped FourierTransform ENNReal
namespace Sharpness.Packing

variable {d : ℕ} (L : Submodule ℤ (Space d)) [DiscreteTopology L]
variable {F : Set (Space d)} {g : Space d → ℂ}

theorem lattice_vadd_invariant (M : Submodule ℤ (Space d)) :
    VAddInvariantMeasure M (Space d) volume :=
  ⟨fun i s _ => measure_preimage_add volume (i : Space d) s⟩

theorem unfold_integral (hF : IsAddFundamentalDomain L F volume) (hg : Integrable g) :
    (∫ x in F, ∑' i : L, g ((i : Space d)+x)) = ∫ x, g x := by
  let := lattice_vadd_invariant L
  have : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  change (∫ x in F, ∑' i : L, g (i +ᵥ x)) = ∫ x, g x
  rw [hF.integral_eq_tsum'' g hg, integral_tsum]
  · exact fun i => (hg.1.comp_quasiMeasurePreserving
      (measurePreserving_vadd i volume).quasiMeasurePreserving).restrict
  · rw [← hF.lintegral_eq_tsum'' (‖g ·‖ₑ)]
    exact ne_of_lt hg.2

theorem phase_integral_period {y i : Space d}
    (hi : ∃ m : ℤ, inner ℝ y i = (m : ℝ)) (x : Space d) :
    phase y (i+x) = phase y x := by
  obtain ⟨m,hm⟩ := hi
  unfold phase
  rw [inner_add_right, hm, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have h : ((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I =
      ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem unfold_phase_dual (y : Space d) (hy : ∀ i : L, ∃ m : ℤ, inner ℝ y i = (m : ℝ))
    (hF : IsAddFundamentalDomain L F volume) (hg : Integrable g) :
    (∫ x in F, (∑' i : L, g ((i : Space d)+x)) * phase y x) = 𝓕 g y := by
  let f (x : Space d) := g x * phase y x
  have hf : Integrable f := by
    have hc : Continuous (phase y) := by unfold phase; fun_prop
    refine hg.norm.mono' (hg.1.mul hc.aestronglyMeasurable) (.of_forall fun x => ?_)
    simp [f, phase, Complex.norm_exp]
  calc
    _ = ∫ x in F, ∑' i : L, f ((i : Space d)+x) := by
      apply integral_congr_ae
      exact .of_forall fun x => by
        dsimp only
        rw [← tsum_mul_right]
        apply tsum_congr
        intro i
        rw [show f ((i : Space d)+x) = g ((i : Space d)+x) * phase y ((i : Space d)+x)
          from rfl, phase_integral_period (hy i)]
    _ = ∫ x, f x := unfold_integral L hF hf
    _ = 𝓕 g y := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      exact .of_forall fun x => by
        simp only [f, phase, real_inner_comm y x, smul_eq_mul, mul_comm]

theorem unfold_phase
    (h : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, inner ℝ x y = (m : ℝ)) (y : L)
    (hF : IsAddFundamentalDomain L F volume) (hg : Integrable g) :
    (∫ x in F, (∑' i : L, g ((i : Space d)+x)) * phase y x) = 𝓕 g (y : Space d) :=
  unfold_phase_dual L y (fun i => h y y.property i i.property) hF hg

#print axioms unfold_integral
#print axioms phase_integral_period
#print axioms unfold_phase_dual
#print axioms unfold_phase

end Sharpness.Packing
