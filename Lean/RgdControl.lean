import RgdShape
import Sharpness.CEWitness

/-! Why the rigidity conclusions need hypotheses beyond upper density. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem model_even (h : d = 8 ∨ d = 24) (x : Space d) (hx : x ∈ model d) :
    ∃ m : ℕ, ‖x‖ ^ 2 = 2*m := by
  rcases h with rfl|rfl
  · exact Eight.even_norm x hx
  exact Leech.normalized_even Leech.Golay.code hx

theorem Shape.grid (h : d = 8 ∨ d = 24) (hs : Shape (radius d) S) : SquaredGrid 2 S := by
  obtain ⟨z,e,rfl⟩ := hs
  simp only [div_self (radius_pos d).ne',one_smul]
  apply Set.Pairwise.image
  intro x hx y hy _
  change ∃ n : ℕ, dist (z+e x) (z+e y) ^ 2 = 2*n
  rw [dist_add_left,e.isometry.dist_eq,dist_eq_norm]
  exact model_even h _ ((model d).sub_mem hx hy)

theorem Shape.restore (hr : 0 < r) (hs : Shape r ((r/radius d) • S)) : Shape (radius d) S := by
  obtain ⟨z,e,he⟩ := hs
  have hi := radius_pos d
  have hp := div_pos hr hi
  have inj : Function.Injective (fun x : Space d => (r/radius d) • x) := (HalfMass.scale hp).injective
  refine ⟨(r/radius d)⁻¹ • z,e,?_⟩
  apply Set.image_injective.mpr inj
  change (r/radius d) • S = _
  rw [he,Set.image_image]
  simp only [div_self hi.ne',one_smul,smul_add,smul_inv_smul₀ hp.ne']

theorem unrestricted_counterexample (h : d = 8 ∨ d = 24) (hr : 0 < r) :
    ∃ S : Set (Space d), Separated r S ∧ upper S = density d r ∧ ¬ Shape r S := by
  have hi := radius_pos d
  obtain ⟨S,hs,hu,hn⟩ := off_grid_maximizer d (by omega) _ hi
  refine ⟨(r/radius d) • S,separated_scale hi hr hs,?_,fun hw => hn ((hw.restore hr).grid h)⟩
  rw [upper_scale S (div_pos hr hi),hu,density_scale d (radius d) r hi hr,
    ← inv_pow,inv_div]


#print axioms model_even
#print axioms Shape.grid
#print axioms Shape.restore
#print axioms unrestricted_counterexample
end Sharpness.Packing.Rigidity
