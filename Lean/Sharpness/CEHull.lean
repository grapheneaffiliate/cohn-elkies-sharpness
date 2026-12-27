import Sharpness.CETorus
import Sharpness.CELatticeCount

/-! The complete difference set of a dense integral packing. -/
set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
open MeasureTheory
variable {d : ℕ} {r : ℝ} {S : Set (Space d)}

theorem grid_threshold : (2:ℝ)/3 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 1 := by
  have h : 0 < Real.sqrt 2 := by positivity
  constructor
  · rw [lt_div_iff₀ h]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · rw [div_lt_iff₀ h]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem full_differences (he : ENNReal.ofReal (1 / Real.sqrt 2) < upper S)
    (hi : IntegralHull (hullZ S)) [DiscreteTopology (hullZ S)] [IsZLattice ℝ (hullZ S)] :
    ZLattice.covolume (hullZ S) volume = 1 ∧
      differences S = (hullZ S : Set (Space d)) := by
  obtain ⟨z,hz⟩ : S.Nonempty := by
    by_contra! h
    rw [h] at he
    simp [upper] at he
  let L := hullZ S
  have hsub : ∀ x ∈ S, x-z ∈ L := fun x hx => sub_mem_hullZ hx hz
  have hu := he.trans_le (upper_le_inv_covolume L z hsub)
  have hp := ZLattice.covolume_pos L volume
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), one_div, one_div,
    inv_lt_inv₀ (by positivity) hp] at hu
  have hv := covolume_eq_one_of_lt_sqrt_two L hi hu
  refine ⟨hv, Set.Subset.antisymm Submodule.subset_span ?_⟩
  let T := {x | x-z ∈ L}
  have ht : upper T ≤ 1 := by
    have h := upper_le_inv_covolume L (S := T) z (fun _ hx => hx)
    rwa [hv,div_one,ENNReal.ofReal_one] at h
  intro v hv'
  apply displacements_realized ((ENNReal.ofReal_le_ofReal grid_threshold.1.le).trans_lt he) ht (fun {x} hx => hsub x hx) v
  intro x hx
  change x+v-z ∈ L
  rw [add_sub_right_comm]
  exact L.add_mem (hsub x hx) hv'

theorem grid_structure (hd : 0 < d) (hr : 0 < r)
    (hs : Separated r S) (he : ENNReal.ofReal (1 / Real.sqrt 2) < upper S) (hp : LP d r = 1)
    (hg : SquaredGrid 2 S) :
    ∃ (_ : DiscreteTopology (hullZ S)) (_ : IsZLattice ℝ (hullZ S)),
      IntegralHull (hullZ S) ∧ ZLattice.covolume (hullZ S) volume = 1 ∧
      differences S = (hullZ S : Set (Space d)) ∧
      (∀ x ∈ hullZ S, x ≠ 0 → r ≤ ‖x‖) := by
  have he' : ENNReal.ofReal (LP d r / 2) < upper S := by
    rw [hp]
    exact (ENNReal.ofReal_le_ofReal (show 1/2 ≤ 1 / Real.sqrt 2 by
      linarith [grid_threshold.1])).trans_lt he
  let _ := hullZ_discrete hg
  let _ := hullZ_lattice hd hr hs he'
  have hi : IntegralHull (hullZ S) := fun _ hx _ hy => hullZ_integral hg hx hy
  obtain ⟨hv,hD⟩ := full_differences he hi
  refine ⟨inferInstance,inferInstance,hi,hv,hD,?_⟩
  · intro x hx hn
    obtain ⟨a,ha,b,hb,rfl⟩ := (show x ∈ differences S from hD.symm ▸ hx)
    rw [← dist_eq_norm]
    exact hs ha hb (sub_ne_zero.mp hn)

#print axioms grid_threshold
#print axioms full_differences
#print axioms grid_structure

end Sharpness.Packing
