import StbCompact

/-! A countable basis built from finite covers at each window and tolerance. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

open TopologicalSpace

theorem countable_local [h : Fact (0 < r)] :
    SecondCountableTopology (Config d r) := by
  let O (ij : ℕ × ℕ) (U : Config d r) :=
    interior {V : Config d r | Close ij.1 (1/(ij.2+1)) U.pts V.pts}
  have hc (ij : ℕ × ℕ) :
      ∃ t : Finset (Config d r), Set.univ ⊆ ⋃ U ∈ t, O ij U := by
    apply isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior)
    intro U _
    exact Set.mem_iUnion.mpr ⟨U,mem_interior_iff_mem_nhds.mpr
      (close_nhds h.out U ij.1 (by positivity : 0 < 1/((ij.2:ℝ)+1)))⟩
  choose t ht using hc
  let B := ⋃ ij : ℕ × ℕ, O ij '' (t ij : Set (Config d r))
  have hb : B.Countable := Set.countable_iUnion fun ij =>
    (t ij).finite_toSet.countable.image _
  refine IsTopologicalBasis.secondCountableTopology ?_ hb
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro W hw
    obtain ⟨ij,hij⟩ := Set.mem_iUnion.mp hw
    obtain ⟨U,_,rfl⟩ := hij
    exact isOpen_interior
  intro U W hU ho
  obtain ⟨R,ε,_,he,hw⟩ := open_iff.mp ho U hU
  obtain ⟨n,hn⟩ := exists_nat_gt (R+ε)
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos he)
  obtain ⟨V,hV⟩ := Set.mem_iUnion.mp (ht (n,m) (Set.mem_univ U))
  obtain ⟨hv,h⟩ := Set.mem_iUnion.mp hV
  refine ⟨O (n,m) V,Set.mem_iUnion.mpr ⟨(n,m),V,hv,rfl⟩,h,?_⟩
  intro X hx
  have ha : Close n (1/((m:ℝ)+1)) V.pts U.pts := interior_subset h
  have hb' : Close n (1/((m:ℝ)+1)) V.pts X.pts := interior_subset hx
  have ha' := ha.mono hn.le hm.le
  exact hw X (compose_close he ⟨ha'.2,ha'.1⟩ (hb'.mono hn.le hm.le))

instance [Fact (0 < r)] : SecondCountableTopology (Config d r) := countable_local

#print axioms countable_local
end Sharpness.Packing.Stability
