import DilCost

/-! The finite remainder is nonnegative and at most quadratic in the change of scale. -/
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

variable [DiscreteTopology J] [IsZLattice ℝ J]

theorem cost_nonneg (h : Reps J X s) (h₀ : 0 ∈ X) (hw : Witness P f X)
    (ha : DualApprox P.r f) (hv : Core J s t P.r H) (hu : 1/2 ≤ u) :
    0 ≤ cost s t f u := by
  simpa using cost_lower h h₀ hw ha hv (S:=∅) (K:=∅) (by simp) (by simp) hu

theorem cost_upper (hd : 5 ≤ d) (h : Reps J X s) (h₀ : 0 ∈ X) (hw : Witness P f X)
    (ha : DualApprox P.r f) (hv : Core J s t P.r H) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1/2 ≤ u → u ≤ 3/2 → cost s t f u ≤ C*(u-1)^2 := by
  obtain ⟨C,hC,hc⟩ := core_symmetric (smooth hd hw.opt) s t
  refine ⟨C+1,by positivity,fun u hl hu => ?_⟩
  have hv' : |u-1| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp := cost_nonneg h h₀ hw ha hv (show 1/2 ≤ 1-(u-1) by linarith)
  have he := mul_le_mul_of_nonneg_left (inv_pair d hv') (Nat.cast_nonneg (α:=ℝ) s.card)
  have h₁ := hc _ hv'
  rw [show 1+(u-1) = u by ring] at he h₁
  unfold cost at hp ⊢
  linarith only [he,h₁,hp,origin_bound hv h hw,sq_nonneg (u-1)]

def Budget (f : Space d → ℂ) (Y : Set (Space d)) :=
  ∃ H C : ℝ, 0 < H ∧ 0 < C ∧
    ∀ u : ℝ, 1 ≤ u → u ≤ 3/2 → ∀ S : Finset (Space d),
      (∀ x ∈ S, x ∈ Y ∧ H < ‖x‖) → ∑ x ∈ S, ‖f (u • x)‖ ≤ C*(u-1)^2

theorem budget_left (hd : 5 ≤ d) (h : Reps J X s) (h₀ : 0 ∈ X) (hw : Witness P f X)
    (ha : DualApprox P.r f) : Budget f (J:Set (Space d)) := by
  obtain ⟨H,hH,t,hv⟩ := core_exists J s P.hr
  obtain ⟨C,hC,hc⟩ := cost_upper hd h h₀ hw ha hv
  have hs : 1 ≤ (s.card:ℝ) := by exact_mod_cast (show 1 ≤ s.card from card_pos.mpr (h.nonempty h₀))
  refine ⟨H,C,hH,hC,fun u hu hu' S hS => ?_⟩
  have hl : 1/2 ≤ u := by linarith
  have hh := cost_lower h h₀ hw ha hv hS (K:=∅) (by simp) hl
  simp only [sum_empty,mul_zero,add_zero] at hh
  exact (le_mul_of_one_le_left (by positivity) hs).trans (hh.trans (hc u hl hu'))

#print axioms cost_nonneg
#print axioms cost_upper
#print axioms budget_left
end Sharpness.Packing.Periodic.Dilation
