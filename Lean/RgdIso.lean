import RgdControl
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! Convert isometries of whole lattices into linear isometries in the fixed real Euclidean space. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem linear_image {L M : Submodule ℤ (Space d)} (e : Space d ≃ᵢ Space d)
    (he : e '' (L : Set (Space d)) = (M : Set (Space d))) :
    e.toRealLinearIsometryEquiv '' (L : Set (Space d)) = (M : Set (Space d)) := by
  have hzero : e 0 ∈ M := he.subset ⟨0,L.zero_mem,rfl⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    exact M.sub_mem (he.subset ⟨x,hx,rfl⟩) hzero
  intro hy
  obtain ⟨x,hx,hxy⟩ := he.symm.subset (M.add_mem hy hzero)
  exact ⟨x,hx,by rw [IsometryEquiv.toRealLinearIsometryEquiv_apply,hxy,add_sub_cancel_right]⟩

theorem common_target {L M : Submodule ℤ (Space d)} {K : Set (Space d)}
    (hl : ∃ e : Space d ≃ᵢ Space d, e '' (L : Set (Space d)) = K)
    (hm : ∃ e : Space d ≃ᵢ Space d, e '' (M : Set (Space d)) = K) :
    ∃ u : Space d ≃ₗᵢ[ℝ] Space d, u '' (L : Set (Space d)) = (M : Set (Space d)) := by
  obtain ⟨e,he⟩ := hl
  obtain ⟨g,hg⟩ := hm
  refine ⟨_,linear_image (e.trans g.symm) ?_⟩
  change (g.symm ∘ e) '' (L : Set (Space d)) = _
  rw [Set.image_comp,he,← hg,← Set.image_comp]
  have h : (g.symm ∘ g : Space d → Space d) = id := by ext x; simp
  rw [h,Set.image_id]

/-- Reduction to the rootless rank-24 lattice classification in any concrete realization. -/
theorem rank_twenty_four (K : Set (Space 24))
    (hh : ∀ (L : Submodule ℤ (Space 24)) [DiscreteTopology L] [IsZLattice ℝ L],
      ZLattice.covolume L volume = 1 → (∀ x ∈ L, ∃ m : ℕ, ‖x‖ ^ 2 = 2*m) →
      Separated 2 (L : Set (Space 24)) →
      ∃ e : Space 24 ≃ᵢ Space 24, e '' (L : Set (Space 24)) = K) :
    Identifies 24 := by
  intro L _ _ _ hv he hs
  rw [radius_twenty_four] at hs
  have hd : 24 = 8 ∨ 24 = 24 := Or.inr rfl
  obtain ⟨_,_,hv',hs',_⟩ := model_data hd
  rw [radius_twenty_four] at hs'
  exact common_target (hh L hv he hs) (hh _ hv' (model_even hd) hs')


#print axioms linear_image
#print axioms common_target
#print axioms rank_twenty_four
end Sharpness.Packing.Rigidity
