import PerRapid

/-! An exact set of representatives for a periodic configuration, without repeated cosets. -/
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

open ZSpan
structure Reps (L : Submodule ℤ (Space d)) (X : Set (Space d))
    (s : Finset (Space d)) : Prop where
  sub : (s : Set (Space d)) ⊆ X
  shift : L ≤ periods X
  cover : ∀ x ∈ X, ∃ y ∈ s, x-y ∈ L
  distinct : ∀ x ∈ s, ∀ y ∈ s, x-y ∈ L → x = y

theorem reps_exist [DiscreteTopology L] [IsZLattice ℝ L]
    (hr : 0 < r) (hs : Separated r X) (hp : L ≤ periods X) : ∃ s, Reps L X s := by
  classical
  obtain ⟨B,rfl⟩ := lattice_frame L
  let F := fundamentalDomain B
  obtain ⟨R,hR⟩ := (fundamentalDomain_isBounded B).subset_closedBall 0
  let s := (view X 0 R).filter (· ∈ F)
  have hm (x : Space d) : x ∈ s ↔ x ∈ X ∧ x ∈ F := by
    unfold s
    rw [mem_filter,mem_view hr hs]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,mem_closedBall.mp (hR h.2)⟩,h.2⟩⟩
  refine ⟨s,fun _ hx => ((hm _).mp hx).1,hp,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,_⟩ := exist_unique_vadd_mem_fundamentalDomain B x
    refine ⟨x+(u:Space d),(hm _).mpr ⟨(mem_period.mp (hp u.property) x).mpr hx,
      by rw [add_comm];exact hu⟩,?_⟩
    rw [sub_add_cancel_left]
    exact (lattice B).neg_mem u.property
  intro x hx y hy he
  have hh := exist_unique_vadd_mem_fundamentalDomain B y
  have h₁ : (⟨x-y,he⟩ : lattice B) +ᵥ y ∈ F := by
    change x-y+y ∈ F
    rw [sub_add_cancel]
    exact ((hm x).mp hx).2
  have h₂ : (0 : lattice B) +ᵥ y ∈ F := by rw [zero_vadd];exact ((hm y).mp hy).2
  exact sub_eq_zero.mp (congrArg Subtype.val (hh.unique h₁ h₂) : x-y = 0)

theorem Reps.mem (h : Reps L X s) (hx : x ∈ s) (hy : y ∈ L) : y+x ∈ X := by
  rw [add_comm]
  exact (mem_period.mp (h.shift hy) x).mpr (h.sub hx)

theorem Reps.nonempty (h : Reps L X s) (hx : 0 ∈ X) : s.Nonempty := by
  obtain ⟨x,hx',_⟩ := h.cover 0 hx
  exact ⟨x,hx'⟩

theorem Reps.param (h : Reps L X s) :
    ∃ e : (s × L) ≃ X, ∀ (a : s) (u : L), (e (a,u)).val = u.val + a.val := by
  let g (v : s × L) : X := ⟨v.2.val + v.1.val,h.mem v.1.property v.2.property⟩
  have hi : Function.Injective g := by
    rintro ⟨a,u⟩ ⟨b,v⟩ he
    have he' : u.val + a.val = v.val + b.val := congrArg Subtype.val he
    have hab : a = b := by
      apply Subtype.ext
      apply h.distinct a a.property b b.property
      rw [show a.val-b.val = v.val-u.val by
        rw [eq_sub_iff_add_eq];calc
          _ = u.val + a.val - b.val := by abel
          _ = _ := by rw [he',add_sub_cancel_right]]
      exact L.sub_mem v.property u.property
    subst b
    have hue : u = v := Subtype.ext (add_right_cancel he')
    rw [hue]
  have hu : Function.Surjective g := by
    rintro ⟨x,hx⟩
    obtain ⟨a,ha,he⟩ := h.cover _ hx
    exact ⟨(⟨a,ha⟩,⟨x-a,he⟩),Subtype.ext (sub_add_cancel x a)⟩
  exact ⟨Equiv.ofBijective g ⟨hi,hu⟩,fun _ _ => rfl⟩

#print axioms reps_exist
#print axioms Reps.param
end Sharpness.Packing.Periodic
