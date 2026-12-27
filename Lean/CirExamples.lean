import CirSupply
import CirCenter
import CirPrepare
import PerExamples

/-! The form constructed from either exact packing kills the half-period central coefficient. -/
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

theorem sieve_examples (hd : d = 8 ∨ d = 24) :
    ∃ (B : Basis (Fin d) ℝ (Space d)) (a : ℝ) (x : Space d) (n K : ℕ),
      Sieve (lattice B) a x n K ∧ 2 ∣ n ∧
      gaussSum B a x 0 1 0 = 1 ∧ gaussSum B a x 1 2 0 = 0 := by
  obtain ⟨hd',P,f,X,L,a,b,N,_,h⟩ := ambient_of_equality (d:=d) (by omega)
    (by norm_num : 0 < (1:ℝ)) (MagicBridge.sharp hd 1 one_pos)
  obtain ⟨m,hm,hN,hs⟩ := h.motifs
  let n := m*2
  have hn : 0 < n := Nat.mul_pos hm (by decide)
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ := h.discrete
  let _ := h.full
  obtain ⟨s,hr⟩ := hs n hn (dvd_mul_right _ _)
  have hN' : N ∣ n := hN.trans (dvd_mul_right _ _)
  obtain ⟨T,E,U,D,ht⟩ := h.paired_mesh hd' hr hN'
  obtain ⟨_,hT,_,_,c,F,h0,_,hl⟩ := ht.physical
  obtain ⟨y,_,G,H,_,_,_,hy⟩ := prepare h.form h.dualForm h.prod hN' hn hT
    (hr.space_support h.inc h.ar.rooted) (hl 0 (by simpa using h0))
  obtain ⟨B,hB⟩ := lattice_frame L
  rw [← hB] at hy
  have hp : 2 ∣ n := dvd_mul_left _ _
  exact ⟨B,_,_,_,_,hy,hp,center_one _ _ _,hy.center_small (h:=1) (q:=2) (by simp) (by decide) hp⟩

#print axioms sieve_examples

theorem supply_examples (hd : d = 8 ∨ d = 24) :
    ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d))
      (L : Submodule ℤ (Space d)) (a b : ℝ) (N n : ℕ) (s : Finset (Space d)),
      P.r = unitRadius d ∧ Scene P f X L a b N n s := by
  obtain ⟨hd',P,f,X,L,a,b,N,hp,h⟩ := ambient_of_equality (d:=d) (by omega)
    (by norm_num : 0 < (1:ℝ)) (MagicBridge.sharp hd 1 one_pos)
  obtain ⟨n,s,hs,_⟩ := scene_exists hd' h hp
  exact ⟨P,f,X,L,a,b,N,n,s,hp,hs⟩

#print axioms supply_examples
end Sharpness.Packing.Periodic.Circle
