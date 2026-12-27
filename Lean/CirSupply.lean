import CirPaired

/-! Unweighted progressions on the period lattice and the reciprocal of the ambient lattice. -/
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

def Supply (Y : Set (Space d)) :=
  ∃ a c v : ℝ, ∃ k : ℕ, 0 < a ∧ 0 < c ∧ 0 < k ∧
    ∀ᶠ r : ℝ in atTop, Multiple k (r-v) → Plentiful Y a r c

theorem Cutoff.supply [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : Cutoff d m) (hd : 0 < d) (hf : Form L a) (hb : Form (dual L) b)
    (he : a*b = N) (hN : N ∣ n) (hm : m ∣ n) (hn : 0 < n) (hs : Support L n Y) :
    Supply Y := by
  obtain ⟨B,rfl⟩ := lattice_frame L
  let i : Fin d := ⟨0,hd⟩
  have h : n • B i ∈ Y := by
    simpa only [zero_add] using hs.shift _ hs.zero _ (gen B i)
  have hz : n • B i ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ];exact smul_ne_zero (by positivity) (B.ne_zero _)
  obtain ⟨k,hk,_,c,hc',hh⟩ := hc.through hf hb he hN hm hn hs h hz
  exact ⟨a,c,_,k,hf.pos,hc',hk,hh⟩

structure Scene (P : Params) (f : Space d → ℂ) (X : Set (Space d))
    (L : Submodule ℤ (Space d)) (a b : ℝ) (N n : ℕ) (s : Finset (Space d)) : Prop where
  ambient : Ambient P f X L a b N
  pos : 0 < n
  reps : Reps (mult L n) X s
  left : Supply ((mult L n) : Set (Space d))
  right : Supply ((dual L) : Set (Space d))

theorem scene_exists (hd : 5 ≤ d) (h : Ambient P f X L a b N) (hp : P.r = unitRadius d) :
    ∃ (n : ℕ) (s : Finset (Space d)), Scene P f X L a b N n s ∧
      ((d = 8 ∨ d = 24) ∨ ShortPair f) := by
  let _ := h.discrete
  let _ := h.full
  obtain ⟨m,hm,hc⟩ := cutoff_exists hd
  obtain ⟨M,hM,hN,hs⟩ := h.motifs
  let n := M*m
  have hn : 0 < n := Nat.mul_pos hM hm
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s,hr⟩ := hs n hn (dvd_mul_right _ _)
  have hnN : N ∣ n := hN.trans (dvd_mul_right _ _)
  have hnm : m ∣ n := dvd_mul_left _ _
  obtain ⟨T,E,U,D,hg⟩ := h.paired_mesh hd hr hnN
  refine ⟨n,s,⟨h,hn,hr,?_,?_⟩,paired_result h hp hr (by omega) hnN hc hnm hg⟩
  · exact hc.supply (by omega) h.form h.dualForm h.prod hnN hnm hn
      ⟨(mult L n).zero_mem,mult_le L n,fun _ hx _ hy =>
        (mult L n).add_mem hx (mult_of_mem _ hy)⟩
  have ha : Form (dual (dual L)) a := by rw [dual_dual]; exact h.form
  exact hc.supply (by omega) h.dualForm ha ((mul_comm _ _).trans h.prod) hnN hnm hn
    ⟨(dual L).zero_mem,Set.Subset.rfl,fun _ hx _ hy =>
      (dual L).add_mem hx ((dual L).smul_of_tower_mem _ hy)⟩

theorem scene_of_equality (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    (d = 8 ∨ d = 24) ∨
    (5 ≤ d ∧ ∃ (P : Params) (f : Space d → ℂ) (X : Set (Space d))
      (L : Submodule ℤ (Space d)) (a b : ℝ) (N n : ℕ) (s : Finset (Space d)),
      P.r = unitRadius d ∧ Scene P f X L a b N n s ∧ ShortPair f) := by
  obtain ⟨hd',P,f,X,L,a,b,N,hp,h⟩ := ambient_of_equality hd hr he
  obtain ⟨n,s,hs,hh⟩ := scene_exists hd' h hp
  exact hh.imp_right fun h' => ⟨hd',_,_,_,_,_,_,_,_,_,hp,hs,h'⟩

#print axioms Cutoff.supply
#print axioms scene_exists
#print axioms scene_of_equality
end Sharpness.Packing.Periodic.Circle
