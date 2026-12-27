import DilLimit

/-! Choose a fixed finite core covering every translate near the minimum distance. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Dilation
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}


open Rigid HalfMass
open _root_.Sharpness.Packing.Periodic.Circle
variable {P : Params} {n m q N : ℕ}
variable {u v H M D C₀ : ℝ} {S K : Finset (Space d)}
variable {φ ψ : 𝓢(Space d,ℂ)}

structure Core (J : Submodule ℤ (Space d)) (s t : Finset (Space d)) (r H : ℝ) : Prop where
  zero : (0:Space d) ∈ t
  sub : ∀ x ∈ t, x ∈ J
  radius : ∀ x ∈ t, ‖x‖ ≤ H
  far : ∀ i : s × s, ∀ x ∈ J, x ∉ t → 2*r ≤ ‖x+diff i‖

theorem core_exists (J : Submodule ℤ (Space d)) [DiscreteTopology J]
    (s : Finset (Space d)) (hr : 0 < r) :
    ∃ H : ℝ, 0 < H ∧ ∃ t, Core J s t r H := by
  obtain ⟨a,ha,hs⟩ := positive_spacing J
  let H := 2*r + ∑ i : s × s, ‖diff i‖
  have hH : 0 < H := by unfold H;positivity
  let t := view (J:Set (Space d)) 0 H
  have ht (x : Space d) : x ∈ t ↔ x ∈ J ∧ ‖x‖ ≤ H := by rw [mem_view ha hs,dist_zero_right];rfl
  refine ⟨H,hH,t,(ht _).mpr ⟨J.zero_mem,by simpa using hH.le⟩,fun x h => ((ht x).mp h).1,
    fun x h => ((ht x).mp h).2,?_⟩
  intro i x hx hn
  have hx' : H < ‖x‖ := lt_of_not_ge (fun h => hn ((ht _).mpr ⟨hx,h⟩))
  have hb : ‖diff i‖ ≤ ∑ j : s × s, ‖diff j‖ :=
    single_le_sum (f:=fun j => ‖diff j‖) (fun _ _ => norm_nonneg _) (mem_univ i)
  have hv : ‖x‖ ≤ ‖x+diff i‖ + ‖diff i‖ := by
    simpa using norm_sub_le (x+diff i) (diff i)
  unfold H at hx'
  linarith

theorem Core.scale (h : Core J s t r H) (hu : 1/2 ≤ u)
    (i : s × s) (hx : x ∈ J) (hn : x ∉ t) : r ≤ ‖u • (x+diff i)‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < u)]
  linarith [h.far i x hx hn,mul_le_mul_of_nonneg_right hu (norm_nonneg (x+diff i))]

theorem Core.disjoint (h : Core J s t r H) (hS : ∀ x ∈ S, H < ‖x‖) : Disjoint t S :=
  disjoint_left.mpr fun x hx hy => (hS x hy).not_ge (h.radius x hx)

#print axioms core_exists
#print axioms Core.scale
#print axioms Core.disjoint
end Sharpness.Packing.Periodic.Dilation
