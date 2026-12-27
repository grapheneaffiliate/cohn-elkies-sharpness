import CirArcsInt

/-! A dimension-only cutoff makes the integrated rational correction arbitrarily small. -/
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

theorem arcs_small (hd : 5 ≤ d) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ R : ℝ, ∫ u, arcs d R m u ≤ ε := by
  have ht : Summable (fun q : ℕ => (q:ℝ)^(1-nu d)) :=
    Real.summable_nat_rpow.mpr (by linarith [nu_gt hd])
  have ht' := ht.mul_left (3*size d)
  obtain ⟨s,hs⟩ := summable_iff_vanishing.mp ht' (Set.Iio ε) (gt_mem_nhds hε)
  refine ⟨s.sup id,fun R => (arcs_mass hd R _).trans ?_⟩
  rw [mul_sum]
  apply le_of_lt
  refine hs (Finset.Icc (s.sup id+1) ⌊R⌋₊) ?_
  refine disjoint_left.mpr fun q hq hq' => ?_
  have ha : s.sup id + 1 ≤ q := (mem_Icc.mp hq).1
  exact (Nat.not_succ_le_self (s.sup id)) (ha.trans (Finset.le_sup (f:=id) hq'))

theorem arcs_small_on (hd : 5 ≤ d) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ (R : ℝ) (S : Set ℝ), ∫ u in S, arcs d R m u ≤ ε := by
  obtain ⟨m,hm⟩ := arcs_small hd hε
  exact ⟨m,fun R _ => (setIntegral_le_integral (arcs_int hd _ _)
    (Eventually.of_forall (arcs_nonneg _ _ _))).trans (hm R)⟩

theorem clears_factorial (ht : m.factorial ∣ n) : Clears n m :=
  fun _ h₁ h₂ => (Nat.dvd_factorial h₁ h₂).trans ht

#print axioms arcs_small_on
#print axioms clears_factorial
end Sharpness.Packing.Periodic.Circle
