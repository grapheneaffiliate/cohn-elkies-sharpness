import Sharpness.CELatticeCount

/-!
# A small fundamental domain from a real basis in the lattice

The basis vectors need not span the whole lattice over the integers. Reduce
an exact set of representatives for the full lattice a second time, modulo
the integer span of the given short basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
open MeasureTheory Metric Module ZSpan
open scoped Pointwise
noncomputable section
namespace Sharpness.Packing
variable {d : ℕ}
variable (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]

/-- There is a measurable set of representatives inside any basis cell whose
integer span is contained in the lattice. -/
theorem fundamental_domain_in_cell (b : Basis (Fin d) ℝ (Space d))
    (hb : ∀ i, b i ∈ L) :
    ∃ F : Set (Space d), MeasurableSet F ∧ IsAddFundamentalDomain L F volume ∧
      F ⊆ fundamentalDomain b := by
  let M := Submodule.span ℤ (Set.range b)
  have hm : M ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  let c := Module.Free.chooseBasis ℤ L
  let D := fundamentalDomain (c.ofZLatticeBasis ℝ)
  have hD : MeasurableSet D := fundamentalDomain_measurableSet _
  have hd (x : Space d) : ∃! g : L, (g : Space d) + x ∈ D := by
    let P (K : Submodule ℤ (Space d)) := ∃! g : K, (g : Space d) + x ∈ D
    change P L
    rw [← c.ofZLatticeBasis_span ℝ]
    exact exist_unique_vadd_mem_fundamentalDomain (c.ofZLatticeBasis ℝ) x
  have ha (x : Space d) : ∃! a : M, (a : Space d) + x ∈ fundamentalDomain b :=
    exist_unique_vadd_mem_fundamentalDomain b x
  let F := fundamentalDomain b ∩ ⋃ w : M, (fun y => (w : Space d) + y) ⁻¹' D
  have hF : MeasurableSet F := (fundamentalDomain_measurableSet b).inter
    (MeasurableSet.iUnion fun _ => hD.preimage (measurable_const.add measurable_id))
  refine ⟨F,hF,IsAddFundamentalDomain.mk' hF.nullMeasurableSet ?_,Set.inter_subset_left⟩
  intro x
  obtain ⟨g,hg,hgu⟩ := hd x
  obtain ⟨a,ha',hau⟩ := ha ((g:Space d)+x)
  let j : L := ⟨(a:Space d)+(g:Space d), L.add_mem (hm a.property) g.property⟩
  refine ⟨j,⟨?_,Set.mem_iUnion.mpr ⟨-a,?_⟩⟩,?_⟩
  · change (a:Space d)+(g:Space d)+x ∈ fundamentalDomain b
    rwa [add_assoc]
  · change -((a:Space d)) + ((a:Space d)+(g:Space d)+x) ∈ D
    rwa [add_assoc, neg_add_cancel_left]
  · intro y hy
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hy.2
    change (w:Space d) + ((y:Space d)+x) ∈ D at hw
    have he : (w:Space d) + (y:Space d) = (g:Space d) :=
      congrArg Subtype.val
        (hgu ⟨(w:Space d)+(y:Space d),L.add_mem (hm w.property) y.property⟩
          (by change (w:Space d)+(y:Space d)+x ∈ D; rwa [add_assoc]))
    have he' : -(w:Space d) + (g:Space d) = (y:Space d) := by
      rw [← he, neg_add_cancel_left]
    have hw' : -w = a := by
      apply hau
      change -(w:Space d) + ((g:Space d)+x) ∈ fundamentalDomain b
      rw [← add_assoc, he']
      exact hy.1
    apply Subtype.ext
    change (y:Space d) = (a:Space d)+(g:Space d)
    rw [← hw']
    exact he'.symm

theorem small_fundamental_domain (b : Basis (Fin d) ℝ (Space d))
    (hb : ∀ i, b i ∈ L) {r : ℝ} (hr : ∀ i, ‖b i‖ ≤ 2*r) :
    ∃ F : Set (Space d), IsAddFundamentalDomain L F volume ∧
      F ⊆ closedBall (0 : Space d) (2*(d:ℝ)*r) := by
  obtain ⟨F,_,hF,hsub⟩ := fundamental_domain_in_cell L b hb
  refine ⟨F,hF,?_⟩
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  have e := norm_fract_le b x
  rw [fract_eq_self.mpr (hsub hx)] at e
  calc
    _ ≤ _ := e
    _ ≤ ∑ _ : Fin d, 2*r := Finset.sum_le_sum (fun i _ => hr i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

#print axioms fundamental_domain_in_cell
#print axioms small_fundamental_domain

end Sharpness.Packing
