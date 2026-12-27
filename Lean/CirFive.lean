import CirCutoff

/-! A nonvacuous case at the dimensional endpoint, for the ordinary sum of five squares. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

abbrev cubic (d : ℕ) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

theorem cubic_self (d : ℕ) : dual (lattice (cubic d)) = lattice (cubic d) := by
  rw [dual_lattice]
  have h : reciprocal (cubic d) = cubic d := by
    ext1 i
    apply ext_inner_right ℝ
    intro x
    rw [reciprocal_apply]
    unfold cubic
    rw [OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis]
  rw [h]

theorem cubic_form (d : ℕ) : Form (lattice (cubic d)) 2 := by
  refine ⟨by norm_num,fun x hx => ?_⟩
  have h := dual_pair (show x ∈ dual (lattice (cubic d)) by rwa [cubic_self]) hx
  rwa [Q,div_self (by norm_num : (2:ℝ) ≠ 0),one_mul,← real_inner_self_eq_norm_sq]

theorem five_squares :
    ∃ k : ℕ, 0 < k ∧ Progression ((lattice (cubic 5)) : Set (Space 5)) 2 k 1 := by
  obtain ⟨m,hm,hc⟩ := cutoff_exists (by decide : 5 ≤ 5)
  let L := lattice (cubic 5)
  have hb : Form (dual L) 2 := by rw [cubic_self];exact cubic_form _
  have hs : Support L (4*m) (L:Set (Space 5)) := ⟨L.zero_mem,Set.Subset.rfl,
    fun _ hx _ hy => L.add_mem hx (L.smul_of_tower_mem _ hy)⟩
  obtain ⟨k,hk,_,hp⟩ := hc.through (cubic_form 5) hb (by norm_num : (2:ℝ)*2 = ((4:ℕ):ℝ))
    (dvd_mul_right 4 m) (dvd_mul_left m 4) (by positivity) hs (gen _ 0) ((cubic 5).ne_zero 0)
  have hu : ‖cubic 5 0‖ = 1 := (EuclideanSpace.basisFun (Fin 5) ℝ).orthonormal.1 0
  exact ⟨k,hk,by simpa only [Q,hu,one_pow,mul_one,div_self (by norm_num : (2:ℝ) ≠ 0)] using hp⟩

#print axioms cubic_self
#print axioms cubic_form
#print axioms five_squares
end Sharpness.Packing.Periodic.Circle
