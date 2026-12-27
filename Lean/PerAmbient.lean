import PerNull

/-! An integral ambient lattice maximal at all primes with one scalar period and a reciprocal scale. -/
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

structure Ambient (P : Params) (f : Space d → ℂ) (X : Set (Space d))
    (L : Submodule ℤ (Space d)) (a b : ℝ) (N : ℕ) : Prop where
  ar : Arithmetic P f X
  approx : DualApprox P.r f
  inc : hullZ X ≤ L
  sat : Saturated L a
  dualForm : Form (dual L) b
  hN : 0 < N
  prod : a*b = N

theorem Ambient.form (h : Ambient P f X L a b N) : Form L a := h.sat.1

theorem Ambient.discrete (h : Ambient P f X L a b N) : DiscreteTopology L :=
  h.form.discrete

theorem Ambient.full (h : Ambient P f X L a b N) [DiscreteTopology L] :
    IsZLattice ℝ L := by
  let _ := hull_discrete h.ar.witness h.ar.rooted
  let _ := hull_lattice h.ar.witness h.ar.rooted
  exact full_mono h.inc

theorem ambient_of_equality (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    5 ≤ d ∧ ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d))
      (L : Submodule ℤ (Space d)) (a b : ℝ) (N : ℕ),
      P.r = unitRadius d ∧ Ambient P f X L a b N := by
  obtain ⟨hd',P,f,X,a,_,_,hp,h⟩ := data_of_equality hd hr he
  obtain ⟨L,hl,hs⟩ := h.primal.saturate
  have hf : Form L a := hs.1
  let _ := hull_discrete h.ar.witness h.ar.rooted
  let _ := hull_lattice h.ar.witness h.ar.rooted
  let _ := hf.discrete
  let _ := full_mono hl
  obtain ⟨b,N,hb,hN,hpN⟩ := hf.duality
  exact ⟨hd',P,f,X,L,a,b,N,hp,h.ar,h.approx,hl,hs,hb,hN,hpN⟩

theorem Ambient.motifs (h : Ambient P f X L a b N) :
    ∃ M : ℕ, 0 < M ∧ N ∣ M ∧ ∀ n : ℕ, 0 < n → M ∣ n →
      ∃ s, Reps (mult L n) X s := by
  let _ := h.discrete
  let _ := h.full
  let _ := period_discrete h.ar.witness h.ar.rooted
  let _ := period_lattice h.ar.witness h.ar.rooted
  have hi : periods X ≤ L :=
    fun _ hx => h.inc (in_hull h.ar.rooted (period_mem h.ar.rooted hx))
  obtain ⟨m,hm,hp⟩ := index_multiple hi
  refine ⟨N*m,Nat.mul_pos h.hN hm,dvd_mul_right _ _,fun n hn hmn => ?_⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  apply reps_exist P.hr h.ar.witness.sep
  have h' : m ∣ n := (dvd_mul_left m N).trans hmn
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_mult.mp (mult_dvd _ h' hz)
  exact hp _ hv

#print axioms ambient_of_equality
#print axioms Ambient.motifs
end Sharpness.Packing.Periodic
