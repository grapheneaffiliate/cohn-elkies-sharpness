import PerChar

/-! Periodic supports on both unscaled lattices. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}

structure Support (L : Submodule ℤ (Space d)) (n : ℕ) (X : Set (Space d)) : Prop where
  zero : 0 ∈ X
  sub : X ⊆ L
  shift : ∀ x ∈ X, ∀ v ∈ L, x + n • v ∈ X

def live (L : Submodule ℤ (Space d)) (s : Finset (Space d)) (n : ℕ) : Set (Space d) :=
  {u | u ∈ dual L ∧ amp s (part n u) ≠ 0}

theorem Reps.space_support (h : Reps (mult L n) X s) (hl : hullZ X ≤ L) (h₀ : 0 ∈ X) :
    Support L n (differences X) := by
  refine ⟨⟨0,h₀,0,h₀,(sub_zero _).symm⟩,fun _ hx => hl (Submodule.subset_span hx),?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩ v hv
  exact ⟨x+n • v,(mem_period.mp (h.shift (mult_of_mem _ hv)) x).mpr hx,y,hy,by abel⟩

variable [NeZero n]

theorem live_iff : x ∈ live L s n ↔ Active (mult L n) s (part n x) := by
  simp only [live,Set.mem_ofPred_eq,Active,dual_mult,nat_part]

theorem active_iff : Active (mult L n) s x ↔ n • x ∈ live L s n := by
  rw [live_iff,part_nat]

theorem Reps.freq_support (h : Reps (mult L n) X s) (hl : hullZ X ≤ L) (h₀ : 0 ∈ X) :
    Support (dual L) n (live L s n) := by
  refine ⟨live_iff.mpr ?_,fun _ hx => hx.1,fun u hu v hv => live_iff.mpr ?_⟩
  · rw [show part n (0 : Space d) = 0 by simp [part]]
    exact h.active_sub h₀ (Submodule.zero_mem _)
  rw [part_add,part_nat]
  exact h.active_shift h₀ (fun x hx => hv x (hl hx)) (live_iff.mp hu)

#print axioms Reps.space_support
#print axioms active_iff
#print axioms Reps.freq_support
end Sharpness.Packing.Periodic
