import RgdExample
import FrmEight
import Sharpness.ExPoissonExamples

/-! The canonical lattices, their exact minimum distances, and their stationary laws. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


/-- The two fixed models with their natural normalizations. Only dimensions 8 and 24 are used. -/
def model : (d : ℕ) → Submodule ℤ (Space d)
  | 8 => Eight.lattice
  | 24 => Leech.normalized Leech.Golay.C
  | _ => ⊥

theorem model_eight : model 8 = Eight.lattice := rfl
theorem model_twenty_four : model 24 = Leech.normalized Leech.Golay.C := rfl

def Shape (r : ℝ) (S : Set (Space d)) : Prop :=
  ∃ (z : Space d) (e : Space d ≃ₗᵢ[ℝ] Space d),
    S = (fun x => z + (r / radius d) • e x) '' (model d : Set (Space d))

def Identifies (d : ℕ) : Prop :=
  ∀ (L : Submodule ℤ (Space d)) [DiscreteTopology L] [IsZLattice ℝ L],
    IntegralHull L → ZLattice.covolume L volume = 1 →
    (∀ x ∈ L, ∃ m : ℕ, ‖x‖ ^ 2 = 2*m) → Separated (radius d) (L : Set (Space d)) →
    ∃ e : Space d ≃ₗᵢ[ℝ] Space d, e '' (L : Set (Space d)) = (model d : Set (Space d))

theorem identifies_eight : Identifies 8 := by
  intro L _ _ hi hv he _
  rw [model_eight]
  exact Frame.unique hv he hi

theorem model_data (h : d = 8 ∨ d = 24) :
    ∃ (_ : DiscreteTopology (model d)) (_ : IsZLattice ℝ (model d)),
      ZLattice.covolume (model d) volume = 1 ∧
      Separated (radius d) (model d : Set (Space d)) ∧ ExactMinimum (model d) := by
  rcases h with rfl|rfl
  · rw [model_eight,radius_eight]
    exact ⟨inferInstance,inferInstance,Eight.volume_one,Eight.separated,eight_exact_minimum⟩
  rw [model_twenty_four,radius_twenty_four]
  have hc := Leech.Golay.code
  have := Leech.normalized_lattice hc
  exact ⟨inferInstance,inferInstance,Leech.volume_one hc Leech.Golay.index,
    Leech.normalized_separated hc,leech_exact_minimum⟩

theorem model_witness (h : d = 8 ∨ d = 24) :
    let S := (model d : Set (Space d))
    Separated (radius d) S ∧ PeriodLattice S ∧ upper S = 1 ∧
    ∃ μ : Measure (Space d), IsProbabilityMeasure μ ∧
      VagueStationary μ (orbit S) (radius d) 1 ∧ VagueSupport μ (orbit S) (radius d) S := by
  obtain ⟨_,_,hv,hs,_⟩ := model_data h
  exact ⟨hs,lattice_periodic _,lattice_upper_one _ hv,lattice_stationary (radius_pos d) hs hv⟩

theorem Shape.minimum (hr : 0 < r) (h : d = 8 ∨ d = 24) (hs : Shape r S) :
    Separated r S ∧ ∃ x ∈ S, ∃ y ∈ S, dist x y = r := by
  obtain ⟨_,_,_,hm,_,w,hw,_,he⟩ := model_data h
  obtain ⟨z,e,rfl⟩ := hs
  have hd := radius_pos d
  have hp := div_pos hr hd
  constructor
  · apply Set.Pairwise.image
    intro x hx y hy hne
    change r ≤ dist (z+(r/radius d) • e x) (z+(r/radius d) • e y)
    rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg hp.le,e.isometry.dist_eq]
    exact (div_mul_cancel₀ r hd.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (hm hx hy hne) hp.le)
  have hnorm : ‖w‖ = radius d := by nlinarith [radius_sq d,norm_nonneg w]
  refine ⟨_,Set.mem_image_of_mem _ hw,_,Set.mem_image_of_mem _ (model d).zero_mem,?_⟩
  rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg hp.le,e.isometry.dist_eq,dist_zero_right,hnorm,
    div_mul_cancel₀ r hd.ne']


#print axioms model_eight
#print axioms model_twenty_four
#print axioms identifies_eight
#print axioms model_data
#print axioms model_witness
#print axioms Shape.minimum
end Sharpness.Packing.Rigidity
