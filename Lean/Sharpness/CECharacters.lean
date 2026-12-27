import Sharpness.CETorus
import Sharpness.CEOrthogonal

/-! Density of lattice characters by the complex Stone–Weierstrass theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Sharpness.Packing
open Set Algebra MeasureTheory Submodule
open scoped ComplexConjugate RealInnerProductSpace
variable {d : ℕ} (L : Submodule ℤ (Space d)) (hi : IntegralHull L)

theorem char_ext {f g : C(Tor L,ℂ)} (h : ∀ x : Space d, f (project L x) = g (project L x)) :
    f = g := by
  ext1 q
  exact QuotientAddGroup.induction_on q h

theorem char_neg (i : L) :
    character L hi (-i) = star (character L hi i) := by
  apply char_ext
  intro x
  rw [ContinuousMap.star_apply,character_eval,character_eval]
  change phase (-(i:Space d)) x = conj (phase (i:Space d) x)
  simp [phase,inner_neg_left,← Complex.exp_conj]
  rw [show (2 : ℂ) = 1+1 by norm_num, map_add, map_one]

def charAlg : StarSubalgebra ℂ C(Tor L,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (character L hi))
  star_mem' := by
    change Algebra.adjoin ℂ (range (character L hi)) ≤ star (Algebra.adjoin ℂ (range (character L hi)))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n, rfl⟩
    exact Algebra.subset_adjoin ⟨-n,char_neg L hi n⟩

theorem charAlg_span : (charAlg L hi).toSubalgebra.toSubmodule =
    Submodule.span ℂ (range (character L hi)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_) subset_span
  · apply char_ext
    intro x
    rw [character_eval]
    simp [phase]
  · rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m+n,?_⟩
    apply char_ext
    intro x
    change character L hi (m+n) (project L x) = character L hi m (project L x) * character L hi n (project L x)
    rw [character_eval,character_eval,character_eval]
    exact phase_add_left _ _ _

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem char_separates (hv : ZLattice.covolume L volume = 1) :
    (charAlg L hi).SeparatesPoints := by
  intro x y
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    induction y using QuotientAddGroup.induction_on with
    | _ y =>
      intro hxy
      have hn : x-y ∉ L := fun h => hxy (QuotientAddGroup.eq_iff_sub_mem.mpr h)
      rw [self_dual_of_integral L hi hv] at hn
      push Not at hn
      obtain ⟨u,hu,h⟩ := hn
      let i : L := ⟨u,hu⟩
      refine ⟨_, ⟨character L hi i,Algebra.subset_adjoin ⟨i,rfl⟩,rfl⟩, ?_⟩
      change character L hi i (project L x) ≠ character L hi i (project L y)
      rw [character_eval,character_eval,Ne,phase_same]
      exact fun ⟨n,he⟩ => h n he

theorem character_density (hv : ZLattice.covolume L volume = 1) :
    (Submodule.span ℂ (range (character L hi))).topologicalClosure = ⊤ := by
  let _ := tor_compact L
  rw [← charAlg_span]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (char_separates L hi hv))

#print axioms char_neg
#print axioms charAlg_span
#print axioms char_separates
#print axioms character_density

end Sharpness.Packing
