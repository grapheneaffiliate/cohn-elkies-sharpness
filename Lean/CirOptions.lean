import CirValues

/-! The cyclic equality case gives an entire translated progression. Otherwise every window is shorter. -/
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

variable {E : ℕ} [NeZero n] {F : ZMod n → ℝ}

theorem coset_live (h0 : F 0 ≠ 0) (hd : E ∣ n) (z : ZMod n) (c : ℝ)
    (h : ∀ x, F x = if E ∣ (x-z).val then c else 0) (j : ℤ) : F (((E:ℤ)*j:ℤ):ZMod n) ≠ 0 := by
  have hv : (E ∣ (((↑((E:ℤ)*j):ZMod n)-z).val)) ↔ E ∣ ((0:ZMod n)-z).val := by
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,
      ← ZMod.cast_eq_val,← ZMod.cast_eq_val,ZMod.cast_sub hd,ZMod.cast_sub hd,
      ZMod.cast_intCast hd,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      zero_mul,ZMod.cast_zero]
  rw [h]
  simp only [hv]
  rw [← h]
  exact h0

theorem cyclic_options (h0 : F 0 ≠ 0) (hd : E ∣ n) (hg : Cyclic.GapResult F E) :
    (∀ j : ℤ, F (((E:ℤ)*j:ℤ):ZMod n) ≠ 0) ∨
    (∀ z : ZMod n, ∃ i : ℕ, 0 < i ∧ i < E ∧ F (z+i) ≠ 0) := by
  by_cases hs : ∀ z : ZMod n, ∃ i : ℕ, 0 < i ∧ i < E ∧ F (z+i) ≠ 0
  · exact Or.inr hs
  push Not at hs
  obtain ⟨z,hz⟩ := hs
  obtain ⟨c,_,hh⟩ := hg.2 z hz
  exact Or.inl (coset_live h0 hd z c hh)

def DensePhase (X : Set (Space d)) (a : ℝ) (q : ℕ) (c : ℤ) :=
  ∀ᶠ r : ℝ in atTop, Multiple q (r-c) → Hit X a r

omit [NeZero n] in
theorem phase_hits (hh : ∀ᶠ r : ℝ in atTop, ∀ j : ℤ, F j ≠ 0 → r = c+(T:ℝ)*j → Hit X a r)
    (hl : ∀ j : ℤ, F (((E:ℤ)*j:ℤ):ZMod n) ≠ 0) {C : ℤ} (he : c = C) :
    DensePhase X a (T*E) C := by
  filter_upwards [hh] with r hr h
  obtain ⟨j,hj⟩ := h
  refine hr _ (hl j) ?_
  rw [he,Int.cast_mul,Int.cast_natCast,← mul_assoc,← Nat.cast_mul,← hj]
  ring

#print axioms coset_live
#print axioms cyclic_options
#print axioms phase_hits
end Sharpness.Packing.Periodic.Circle
