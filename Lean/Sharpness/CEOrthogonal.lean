import Sharpness.CEDual
import Sharpness.CEEnergy
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Fourier coefficients on a lattice fundamental domain

A nontrivial lattice character integrates to zero by translating the
fundamental domain through a half-period. Absolute summability then
allows termwise extraction of the Fourier coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
open MeasureTheory Real
open scoped Pointwise RealInnerProductSpace

variable {d : ℕ}

theorem phase_add_right (w x y : Space d) : phase w (x+y) = phase w x * phase w y := by
  simp only [phase,inner_add_right,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_add_left (u v x : Space d) : phase (u+v) x = phase u x * phase v x := by
  simp only [phase,inner_add_left,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_of_integral {x y : Space d} (h : ∃ m : ℤ, ⟪x,y⟫ = m) : phase x y = 1 := by
  obtain ⟨m,hm⟩ := h
  rw [phase,hm,← Complex.exp_int_mul_two_pi_mul_I (-m)]
  congr 1
  push_cast
  ring

private theorem half_period {w : Space d} (hw : w ≠ 0) :
    ∃ z : Space d, phase w z = -1 := by
  have hn := norm_pos_iff.mpr hw
  refine ⟨(1 / (2*‖w‖^2) : ℝ) • w,?_⟩
  rw [phase,real_inner_smul_right,real_inner_self_eq_norm_sq,
    show -2*π*(1/(2*‖w‖^2)*‖w‖^2) = -π by field_simp, Complex.ofReal_neg,neg_mul]
  exact Complex.exp_neg_pi_mul_I


theorem synthesis_continuous (L : Submodule ℤ (Space d))
    (c : L → ℂ) (hc : Summable c) :
    Continuous (fun x : Space d => ∑' i : L, c i * phase (-(i : Space d)) x) := by
  refine continuous_tsum (f := fun (i : L) x => c i * phase (-(i : Space d)) x) ?_ hc.norm ?_
  · intro i
    unfold phase
    fun_prop
  · intro i x
    simp [phase,Complex.norm_exp]

theorem synthesis_periodic (L : Submodule ℤ (Space d))
    (h : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x,y⟫ = m)
    (c : L → ℂ) (j : L) (x : Space d) :
    (∑' i : L, c i * phase (-(i : Space d)) ((j : Space d)+x)) =
      ∑' i : L, c i * phase (-(i : Space d)) x := by
  refine tsum_congr fun i => ?_
  rw [phase_add_right,phase_of_integral (h _ (L.neg_mem i.property) _ j.property),one_mul]

variable (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

theorem integral_phase_zero (F : Set (Space d)) (hF : IsAddFundamentalDomain L F volume)
    {w : Space d} (hw : w ≠ 0) (hp : ∀ y ∈ L, ∃ m : ℤ, ⟪w,y⟫ = m) :
    (∫ x in F, phase w x) = 0 := by
  have : MeasurableVAdd L (Space d) := (inferInstance : MeasurableVAdd L.toAddSubgroup (Space d))
  have : VAddInvariantMeasure L (Space d) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space d) volume)
  obtain ⟨z,hz⟩ := half_period hw
  have hper : ∀ (g : L) (x : Space d), phase w (g +ᵥ x) = phase w x := by
    intro g x
    change phase w ((g : Space d) + x) = phase w x
    rw [phase_add_right,phase_of_integral (hp g g.property),one_mul]
  have hshift : (∫ x in F, phase w x) = -(∫ x in F, phase w x) := by
    calc
      _ = ∫ x in z +ᵥ F, phase w x := hF.setIntegral_eq (hF.vadd_of_comm z) hper
      _ = ∫ x in F, phase w (z+x) :=
        (measurePreserving_vadd z volume).setIntegral_image_emb
          (measurableEmbedding_const_vadd z) (phase w) F
      _ = _ := by simp only [phase_add_right,hz,neg_one_mul,integral_neg]
  exact neg_eq_self.mp hshift.symm

theorem orthogonality
    (h : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x,y⟫ = m)
    (hV : ZLattice.covolume L volume = 1)
    (y : L) (F : Set (Space d)) (hF : IsAddFundamentalDomain L F volume)
    (c : L → ℂ) (hc : Summable c) :
    (∫ x in F, (∑' i : L, c i * phase (-(i : Space d)) x) * phase y x) = c y := by
  have hv : volume.real F = 1 := (ZLattice.covolume_eq_measure_fundamentalDomain L volume hF).symm.trans hV
  have hfin : volume F ≠ ⊤ := by rw [(ENNReal.toReal_eq_one_iff _).mp hv]; simp
  let t (i : L) (x : Space d) := c i * phase (-(i : Space d) + (y : Space d)) x
  have ht : ∀ i x, ‖t i x‖ = ‖c i‖ := by
    intro i x
    simp [t,phase,Complex.norm_exp]
  have hi : ∀ i, Integrable (t i) (volume.restrict F) := by
    intro i
    have hbound : Integrable (fun _ => ‖c i‖) (volume.restrict F) := integrableOn_const hfin
    apply hbound.mono'
    · apply Continuous.aestronglyMeasurable
      unfold t phase
      fun_prop
    · exact Filter.Eventually.of_forall fun x => (ht i x).le
  have hs : Summable fun i => ∫ x in F, ‖t i x‖ := by
    simp only [ht,setIntegral_const,hv,one_smul]
    exact hc.norm
  have hterms (x : Space d) :
      (∑' i : L, c i * phase (-(i : Space d)) x) * phase y x = ∑' i, t i x := by
    rw [← tsum_mul_right]
    exact tsum_congr fun i => by unfold t; rw [phase_add_left,mul_assoc]
  simp_rw [hterms]
  rw [← integral_tsum_of_summable_integral_norm hi hs,tsum_eq_single y]
  · simp [t,phase,hv]
  · intro i hne
    have hw : -(i : Space d) + (y : Space d) ≠ 0 := by
      intro hz
      apply hne
      exact Subtype.ext (neg_add_eq_zero.mp hz)
    have hmem : -(i : Space d) + (y : Space d) ∈ L := L.add_mem (L.neg_mem i.property) y.property
    unfold t
    rw [integral_const_mul,integral_phase_zero L F hF hw (h _ hmem),mul_zero]

#print axioms phase_add_right
#print axioms phase_add_left
#print axioms phase_of_integral
#print axioms synthesis_continuous
#print axioms synthesis_periodic
#print axioms integral_phase_zero
#print axioms orthogonality

end Sharpness.Packing
