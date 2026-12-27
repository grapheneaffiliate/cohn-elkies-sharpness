import OrbExtend

/-! Compactness of the correcting orthogonal maps and convergence of their inverses. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {ι : Type} {F : Ultrafilter ι} {X₁ Y₁ : ι → Set (Space d)}
variable {u v : ι → Space d} {ρ : ι → ℝ} {e : Space d}
local notation "ν" => (F : Filter ι)

variable {V : ι → Orth d}

theorem orth_limit (F : Ultrafilter ι) (V : ι → Orth d) :
    ∃ O : Orth d, ∀ x, Tendsto (fun i => V i x) (F:Filter ι) (𝓝 (O x)) := by
  have h (x : Space d) : ∃ y, Tendsto (fun i => V i x) (F:Filter ι) (𝓝 y) := by
    obtain ⟨y,_,ht⟩ := bounded_limit (F:=F) (u:=fun i => V i x) (c:=0) (R:=‖x‖)
      (Eventually.of_forall (fun i => by rw [dist_zero_right,(V i).norm_map]))
    exact ⟨y,ht⟩
  choose T ht using h
  have ha (x y : Space d) : T (x+y) = T x + T y :=
    tendsto_nhds_unique (ht _) (((ht x).add (ht y)).congr'
      (Eventually.of_forall fun i => (map_add (V i) x y).symm))
  have hb (a : ℝ) (x : Space d) : T (a • x) = a • T x :=
    tendsto_nhds_unique (ht _) (((ht x).const_smul a).congr'
      (Eventually.of_forall fun i => (map_smul (V i) a x).symm))
  have hn (x : Space d) : ‖T x‖ = ‖x‖ :=
    tendsto_nhds_unique (ht x).norm (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ((V i).norm_map x).symm))
  let L : Space d →ₗᵢ[ℝ] Space d :=
    { toFun := T, map_add' := ha, map_smul' := hb, norm_map' := hn }
  exact ⟨L.toLinearIsometryEquiv rfl,ht⟩

theorem orth_inverse (ht : ∀ x, Tendsto (fun i => V i x) ν (𝓝 (O x))) (x : Space d) :
    Tendsto (fun i => (V i).symm x) ν (𝓝 (O.symm x)) := by
  have hh := ht (O.symm x)
  rw [O.apply_symm_apply] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  apply (tendsto_iff_dist_tendsto_zero.mp hh).congr'
  exact Eventually.of_forall fun i => by
    dsimp only
    rw [← (V i).dist_map ((V i).symm x), (V i).apply_symm_apply,dist_comm]

#print axioms orth_limit
#print axioms orth_inverse
end Sharpness.Packing.Horizon
