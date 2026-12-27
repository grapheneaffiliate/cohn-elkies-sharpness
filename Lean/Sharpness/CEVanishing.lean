import Sharpness.CEUnfold

/-!
# Zero periodic mean square implies pointwise vanishing
-/
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ENNReal
namespace Sharpness.Packing

variable {d : ℕ} (L : Submodule ℤ (Space d)) [DiscreteTopology L]
variable {F : Set (Space d)} {g : Space d → ℂ}

theorem periodic_vanishing (hF : IsAddFundamentalDomain L F volume)
    (hb : Bornology.IsBounded F) (hc : Continuous g)
    (hp : ∀ (i : L) (x : Space d), g ((i:Space d)+x) = g x)
    (hz : (∫ x in F, g x * conj (g x)) = 0) : g = 0 := by
  let := lattice_vadd_invariant L
  have : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have he : (∫ x in F, ‖g x‖^2) = 0 := by
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal,
      Complex.ofReal_eq_zero] using hz
  have hi : IntegrableOn (fun x => ‖g x‖^2) F volume :=
    ((hc.norm.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
      subset_closure
  let q (x : Space d) := ENNReal.ofReal (‖g x‖^2)
  have hm : Measurable q := (hc.norm.pow 2).measurable.ennreal_ofReal
  have hs : (∫⁻ x in F, q x) = 0 := by
    unfold q
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _),
      he, ENNReal.ofReal_zero]
  have hall : (∫⁻ x, q x) = 0 := by
    rw [hF.lintegral_eq_tsum'' q]
    have heq (i : L) (x : Space d) : q (i +ᵥ x) = q x := by
      change q ((i : Space d)+x) = q x
      simp only [q,hp]
    simp only [heq,hs,tsum_zero]
  apply Measure.eq_of_ae_eq (μ := volume) _ hc continuous_const
  filter_upwards [(lintegral_eq_zero_iff hm).mp hall] with x hx
  change ENNReal.ofReal (‖g x‖^2) = 0 at hx
  have hsq := le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

theorem periodic_zero (hF : IsAddFundamentalDomain L F volume)
    (hb : Bornology.IsBounded F) (hc : Continuous g)
    (hp : ∀ (i : L) (x : Space d), g ((i:Space d)+x) = g x)
    (hz : (∫ x in F, g x * conj (g x)) = 0) : g 0 = 0 :=
  congrFun (periodic_vanishing L hF hb hc hp hz) 0

#print axioms periodic_vanishing
#print axioms periodic_zero

end Sharpness.Packing
