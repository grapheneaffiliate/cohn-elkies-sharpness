import CryGrid

/-! Unconditional periodic arithmetic reduction at the normalized scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon.Crystal
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {S T G : Motion d} {U V : Orth d} {K : ℝ}

structure Arithmetic (P : Params) (f : Space d → ℂ) (X : Set (Space d)) : Prop where
  rooted : 0 ∈ X
  witness : Witness P f X
  periodic : ∃ n : ℕ, 0 < n ∧ ScaledPeriods X n
  integral : ∃ N : ℕ, 0 < N ∧ IntegralAt (hullZ X) (P.r^2/N)

theorem arithmetic (h : Witness P f X) (h₀ : 0 ∈ X) : Arithmetic P f X :=
  ⟨h₀,h,clear_periods h h₀,clear_gram h h₀⟩

theorem Arithmetic.grid (h : Arithmetic P f X) :
    ∃ N : ℕ, 0 < N ∧ SquaredGrid (P.r^2 / N) X := by
  obtain ⟨N,hN,hi⟩ := h.integral
  have hr := P.hr
  exact ⟨N,hN,hi.grid (by positivity) (fun _ hx => in_hull h.rooted hx)⟩

theorem arithmetic_of_equality (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    5 ≤ d ∧ ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d)),
      P.r = unitRadius d ∧ Arithmetic P f X := by
  obtain ⟨hd',P,hp,f,_,h⟩ := witness_of_equality hd hr he
  obtain ⟨X,hx,hX⟩ := h.rooted
  exact ⟨hd',P,f,X,hp,arithmetic hX hx⟩

theorem grid_of_equality (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    5 ≤ d ∧ ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d)),
      P.r = unitRadius d ∧ 0 ∈ X ∧ Witness P f X ∧
      ∃ (_ : DiscreteTopology (hullZ X)) (_ : IsZLattice ℝ (hullZ X)) (n N : ℕ),
        0 < n ∧ 0 < N ∧ ScaledPeriods X n ∧ SquaredGrid (P.r^2/N) X := by
  obtain ⟨hd',P,f,X,hp,h⟩ := arithmetic_of_equality hd hr he
  let _ := hull_discrete h.witness h.rooted
  obtain ⟨n,hn,he'⟩ := h.periodic
  obtain ⟨N,hN,hg⟩ := h.grid
  exact ⟨hd',P,f,X,hp,h.rooted,h.witness,inferInstance,hull_lattice h.witness h.rooted,
    n,N,hn,hN,he',hg⟩

#print axioms arithmetic_of_equality
#print axioms grid_of_equality
end Sharpness.Packing.Horizon.Crystal
