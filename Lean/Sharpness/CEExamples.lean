import Sharpness.CEGridEight
import Sharpness.CECovolume
import Sharpness.CEPairs

open Sharpness.Packing MeasureTheory ZSpan Module
open scoped FourierTransform
namespace Sharpness.Packing.Example
set_option autoImplicit false
noncomputable section
def e := EuclideanSpace.basisFun (Fin 8) ℝ
abbrev L := Submodule.span ℤ (Set.range e.toBasis)
abbrev F := fundamentalDomain e.toBasis

theorem witint : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, inner ℝ x y = (m : ℝ) := by
  intro x hx y hy
  choose a ha using (e.toBasis.mem_span_iff_repr_mem ℤ x).mp hx
  choose b hb using (e.toBasis.mem_span_iff_repr_mem ℤ y).mp hy
  refine ⟨∑ i, a i*b i,?_⟩
  rw [← e.sum_inner_mul_inner x y, Int.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have ha' : (a i : ℝ) = inner ℝ (e i) x := by
    rw [← e.repr_apply_apply, ← e.coe_toBasis_repr_apply]
    exact ha i
  have hb' : (b i : ℝ) = inner ℝ (e i) y := by
    rw [← e.repr_apply_apply, ← e.coe_toBasis_repr_apply]
    exact hb i
  rw [Int.cast_mul,ha',hb',real_inner_comm x (e i)]

theorem witcov : ZLattice.covolume L volume = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
    (ZSpan.isAddFundamentalDomain e.toBasis volume)]
  rw [measureReal_congr (fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def, e.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]

theorem witbound : 1 ≤ ZLattice.covolume L volume := covolume_ge_one L witint

theorem witphase (y : L) : ∃ g : Space 8 → ℂ, g 0 ≠ 0 ∧ Integrable g ∧
    (∫ x in F, (∑' i : L, g ((i:Space 8)+x)) * phase y x) = 𝓕 g (y:Space 8) := by
  let g := F.indicator (fun _ : Space 8 => (1 : ℂ))
  have hi : Integrable g := by
    apply IntegrableOn.integrable_indicator _ (fundamentalDomain_measurableSet e.toBasis)
    exact integrableOn_const (fundamentalDomain_isBounded e.toBasis).measure_lt_top.ne
  refine ⟨g,?_,hi,unfold_phase L witint y (ZSpan.isAddFundamentalDomain e.toBasis volume) hi⟩
  have h : (0 : Space 8) ∈ F := by
    rw [F, mem_fundamentalDomain]
    simp
  simp [g,h]

theorem witvanish :
    (fun _ : Space 8 => (0 : ℂ)) = 0 :=
  periodic_vanishing L (ZSpan.isAddFundamentalDomain e.toBasis volume)
    (fundamentalDomain_isBounded e.toBasis) continuous_const (by simp) (by simp)

theorem witpairs : ∃ u : Finset (Space 8), u.card ≥ 2 ∧
    ∃ τ : Space 8 → Space 8, ∀ x ∈ u, τ x ∈ u ∧ τ (τ x) = x ∧ x ≠ τ x ∧ dist x (τ x) < 2 := by
  classical
  let y : Space 8 := e 0
  have hy : ‖y‖ = 1 := e.norm_eq_one _
  have hn : (0 : Space 8) ≠ y := by
    intro h
    rw [← h,norm_zero] at hy
    norm_num at hy
  obtain ⟨u,hu,hcover,τ,hτ⟩ := near_matching 2 ({0,y} : Finset (Space 8))
  have hn' := hcover 0 (by simp) y (by simp) hn (by rw [dist_zero_left,hy]; norm_num)
  obtain ⟨x,hx⟩ : u.Nonempty := hn'.elim (fun h => ⟨0,h⟩) (fun h => ⟨y,h⟩)
  exact ⟨u,Finset.one_lt_card.mpr ⟨x,hx,τ x,(hτ x hx).1,(hτ x hx).2.2.1⟩,τ,hτ⟩

#print axioms witint
#print axioms witcov
#print axioms witbound
#print axioms witphase
#print axioms witvanish
#print axioms witpairs

theorem gaussian_integer_eight : ThetaPhase.GaussianPoisson ((↑) : L → Space 8) :=
  gaussian_poisson L witint witcov

theorem maximizer_has_hole : ∃ S : Set (Space 8), S ∩ Metric.ball 0 100 = ∅ ∧
    Separated 1 S ∧ upper S = density 8 1 :=
  density_attained_prescribed (by decide) one_pos Metric.isBounded_ball
    (Set.empty_subset _) (by intro x hx; cases hx)

#print axioms gaussian_integer_eight
#print axioms maximizer_has_hole

end
end Sharpness.Packing.Example
