import Sharpness.ExPoissonShells
import Sharpness.ExEight
import Sharpness.ExTwentyFour
import Sharpness.CELatticeLower
import Sharpness.CEProof

/-!
# The two sharp lattice minima, their shell formulas and an upper test criterion

The lower bounds and the exact shortest lengths come from the explicit
lattices. A sequence approaching cost one is sufficient for the upper
bound. No minimizing Schwartz function is assumed to exist.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
open MeasureTheory
open scoped SchwartzMap
namespace Sharpness.Packing
open HalfMass

variable {d : ℕ}

theorem radius_eight : radius 8 = Real.sqrt 2 := by norm_num [radius]

theorem radius_twenty_four : radius 24 = 2 := by
  have h := radius_sq 24
  norm_num at h
  nlinarith [radius_pos 24]

theorem eight_shell_formula {e : Space 8} (hu : ‖e‖ = 1) :
    PositiveFormula (radius 8) (shellCoeff Eight.lattice) (shellVector e) := by
  rw [radius_eight]
  exact shell_positive_formula _ Eight.integral Eight.volume_one Eight.even_norm hu Eight.separated

theorem leech_shell_formula {e : Space 24} (hu : ‖e‖ = 1) :
    PositiveFormula (radius 24) (shellCoeff (Leech.normalized Leech.Golay.C)) (shellVector e) := by
  rw [radius_twenty_four]
  have hc := Leech.Golay.code
  have := Leech.normalized_lattice hc
  exact shell_positive_formula _ (Leech.normalized_integral hc)
    (Leech.volume_one hc Leech.Golay.index) (fun _ hx => Leech.normalized_even hc hx)
    hu (Leech.normalized_separated hc)

/-- All nonzero lattice vectors meet the squared minimum bound from below,
and some vector attains it. -/
def ExactMinimum (M : Submodule ℤ (Space d)) : Prop :=
  (∀ x ∈ M, x ≠ 0 → 2*((d/24+1 : ℕ) : ℝ) ≤ ‖x‖^2) ∧
    ∃ x ∈ M, x ≠ 0 ∧ ‖x‖^2 = 2*((d/24+1 : ℕ) : ℝ)

theorem exact_minimum_of_separated {M : Submodule ℤ (Space d)}
    (hs : Separated (radius d) (M : Set (Space d)))
    (ha : ∃ x ∈ M, ‖x‖ = radius d) : ExactMinimum M := by
  constructor
  · intro x hx hne
    have h : radius d ≤ ‖x‖ := by simpa using hs hx M.zero_mem hne
    rw [← radius_sq]
    exact pow_le_pow_left₀ (radius_pos d).le h _
  · obtain ⟨x,hx,h⟩ := ha
    exact ⟨x,hx,norm_pos_iff.mp (h.symm ▸ radius_pos d),by rw [h,radius_sq]⟩

theorem eight_exact_minimum : ExactMinimum Eight.lattice :=
  exact_minimum_of_separated (by rw [radius_eight]; exact Eight.separated)
    (by rw [radius_eight]; exact Eight.attained)

theorem leech_exact_minimum : ExactMinimum (Leech.normalized Leech.Golay.C) :=
  exact_minimum_of_separated
    (by rw [radius_twenty_four]; exact Leech.normalized_separated Leech.Golay.code)
    (by rw [radius_twenty_four]; exact leech_attained)

theorem example_witness (hd : d = 8 ∨ d = 24) :
    ∃ (L : Submodule ℤ (Space d)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      IntegralHull L ∧ ZLattice.covolume L volume = 1 ∧
      (∀ x ∈ L, ∃ m : ℕ, ‖x‖^2 = 2*m) ∧ Separated (radius d) (L : Set (Space d)) ∧
      ExactMinimum L ∧ upper (L : Set (Space d)) = 1 ∧
      ∀ e : Space d, ‖e‖ = 1 → PositiveFormula (radius d) (shellCoeff L) (shellVector e) := by
  rcases hd with rfl|rfl
  · exact ⟨Eight.lattice,inferInstance,inferInstance,Eight.integral,Eight.volume_one,
      Eight.even_norm,by rw [radius_eight];exact Eight.separated,
      eight_exact_minimum,lattice_upper_one _ Eight.volume_one,fun _ => eight_shell_formula⟩
  · have hc := Leech.Golay.code
    have hv := Leech.volume_one hc Leech.Golay.index
    have := Leech.normalized_lattice hc
    exact ⟨Leech.normalized Leech.Golay.C,inferInstance,inferInstance,
      Leech.normalized_integral hc,hv,fun _ hx => Leech.normalized_even hc hx,
      by rw [radius_twenty_four];exact Leech.normalized_separated hc,
      leech_exact_minimum,lattice_upper_one _ hv,fun _ => leech_shell_formula⟩

theorem examples_lower (hd : d = 8 ∨ d = 24) :
    1 ≤ LP d (radius d) ∧ 1 ≤ density d (radius d) := by
  obtain ⟨L,_,_,_,_,_,hs,_,hu,hf⟩ := example_witness hd
  have hp : 0 < d := by omega
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  refine ⟨formula_bound (hf (b ⟨0,hp⟩) (b.norm_eq_one _))
    (Ratios_nonempty _ (radius_pos d)),?_⟩
  exact hu.symm.trans_le (le_iSup_of_le (L : Set (Space d)) (le_iSup_of_le hs le_rfl))

theorem examples_unit_of_tests (hd : d = 8 ∨ d = 24)
    (h : ∀ ε : ℝ, 0 < ε → ∃ f : 𝓢(Space d, ℂ),
      Feasible f (radius d) ∧ cost f < 1+ε) :
    LP d (radius d) = 1 ∧ density d (radius d) = 1 := by
  obtain ⟨hl,hg⟩ := examples_lower hd
  have he : LP d (radius d) = 1 := by
    refine le_antisymm (le_of_not_gt ?_) hl
    intro hh
    obtain ⟨f,hf,hc⟩ := h _ (sub_pos.mpr hh)
    have hm : LP d (radius d) ≤ cost f :=
      csInf_le (ratios_bdd _ _) ⟨f,hf,rfl⟩
    linarith
  have hu := cohn_elkies d (by omega) _ (radius_pos d)
  rw [he, ENNReal.ofReal_one] at hu
  exact ⟨he,le_antisymm hu hg⟩

theorem examples_of_tests (hd : d = 8 ∨ d = 24)
    (h : ∀ ε : ℝ, 0 < ε → ∃ f : 𝓢(Space d, ℂ),
      Feasible f (radius d) ∧ cost f < 1+ε) :
    density d (radius d) = ENNReal.ofReal (LP d (radius d)) := by
  obtain ⟨hl,hdens⟩ := examples_unit_of_tests hd h
  rw [hl,hdens,ENNReal.ofReal_one]

#print axioms eight_shell_formula
#print axioms leech_shell_formula
#print axioms eight_exact_minimum
#print axioms leech_exact_minimum
#print axioms example_witness
#print axioms examples_lower
#print axioms examples_unit_of_tests
#print axioms examples_of_tests
end Sharpness.Packing
