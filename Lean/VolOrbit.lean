import VolCompare
import RgdIso

/-! Upper number density is invariant under translations and orthogonal maps, even without a density limit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Volume
open HalfMass Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem upper_image_le (S : Set (Space d)) (e : Space d ≃ᵢ Space d) :
    upper S ≤ upper (e '' S) := by
  let A (X : Set (Space d)) (T : ℝ) : ℝ≥0∞ := ↑(X ∩ ball 0 T).encard
  apply comparison d (A := A S) (B := A (e '' S)) (a := ‖e 0‖ + 1) (by positivity)
  intro R _
  apply ENat.toENNReal_mono
  rw [← e.injective.encard_image (S ∩ ball 0 R)]
  apply Set.encard_le_encard
  rintro _ ⟨x,⟨hx,hR⟩,rfl⟩
  refine ⟨⟨x,hx,rfl⟩,mem_ball.mpr ?_⟩
  have h := dist_triangle (e x) (e 0) 0
  rw [e.isometry.dist_eq,dist_zero_right (e 0)] at h
  rw [mem_ball] at hR
  linarith

theorem upper_isometry (S : Set (Space d)) (e : Space d ≃ᵢ Space d) :
    upper (e '' S) = upper S := by
  apply le_antisymm _ (upper_image_le _ e)
  have h : e.symm '' (e '' S) = S := by
    rw [← Set.image_comp,show (e.symm ∘ e : Space d → Space d) = id by ext; simp,Set.image_id]
  exact (upper_image_le _ e.symm).trans_eq (congrArg upper h)

theorem upper_orbit (S : Set (Space d)) (x : Space d) : upper (orbit S x) = upper S := by
  have h : orbit S x = (IsometryEquiv.addRight x) '' S := by
    ext y
    rw [mem_orbit]
    constructor
    · exact fun hy => ⟨y-x,hy,sub_add_cancel y x⟩
    rintro ⟨w,hw,rfl⟩
    change w+x-x ∈ S
    rwa [add_sub_cancel_right]
  rw [h,upper_isometry]

theorem period_orbit (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L]
    (x : Space d) : PeriodLattice (orbit (L : Set (Space d)) x) := by
  refine ⟨L,inferInstance,inferInstance,fun z hz y => ?_⟩
  rw [mem_orbit,mem_orbit,add_sub_right_comm]
  constructor
  · exact fun h => L.add_mem h hz
  intro h
  have ht := L.sub_mem h hz
  rw [add_sub_cancel_right] at ht
  exact ht

theorem period_scale (ha : 0 < a) (h : PeriodLattice S) : PeriodLattice (a • S) := by
  obtain ⟨L,_,_,hl⟩ := h
  let e : Space d ≃L[ℝ] Space d := HalfMass.scale ha
  let M := ZLattice.comap ℝ L e.symm.toLinearMap
  have hmem (x : Space d) : x ∈ a • S ↔ e.symm x ∈ S := by
    change x ∈ e '' S ↔ _
    rw [← show (e.symm.symm : Space d ≃L[ℝ] Space d) = e from rfl,e.symm.image_symm_eq_preimage]
    rfl
  refine ⟨M,inferInstance,inferInstance,fun z hz x => ?_⟩
  rw [hmem,hmem,map_add]
  exact hl _ hz _


#print axioms upper_image_le
#print axioms upper_isometry
#print axioms upper_orbit
#print axioms period_orbit
#print axioms period_scale
end Sharpness.Packing.Volume
