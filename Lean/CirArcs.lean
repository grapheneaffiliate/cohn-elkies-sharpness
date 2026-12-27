import CirKernel

/-! A nonnegative majorant indexed only by the remaining denominators. -/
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

def band (d : ℕ) (R : ℝ) (q : ℕ) (u : ℝ) :=
  (q:ℝ)^(-nu d) * ∑ h ∈ Finset.Icc (-(q:ℤ)) q, ‖kernel d (u-R^2*(h/q))‖

def arcs (d : ℕ) (R : ℝ) (m : ℕ) (u : ℝ) :=
  ∑ q ∈ Finset.Icc (m+1) ⌊R⌋₊, band d R q u

def Clears (n m : ℕ) := ∀ q : ℕ, 0 < q → q ≤ m → q ∣ n

theorem band_nonneg (d : ℕ) (R : ℝ) (q : ℕ) (u : ℝ) : 0 ≤ band d R q u := by
  unfold band
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)

theorem arcs_nonneg (d : ℕ) (R : ℝ) (m : ℕ) (u : ℝ) : 0 ≤ arcs d R m u :=
  sum_nonneg fun _ _ => band_nonneg _ _ _ _

theorem kernel_le_arcs (d : ℕ) (u : ℝ) (hq : q ∈ Finset.Icc (m+1) ⌊R⌋₊)
    (hh : h ∈ Finset.Icc (-(q:ℤ)) q) :
    (q:ℝ)^(-nu d) * ‖kernel d (u-R^2*(h/q))‖ ≤ arcs d R m u := by
  have ht : band d R q u ≤ arcs d R m u :=
    single_le_sum (f:=fun i => band d R i u) (fun _ _ => band_nonneg _ _ _ _) hq
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht
  exact single_le_sum (f:=fun j : ℤ => ‖kernel d (u-R^2*(j/q))‖)
    (fun _ _ => norm_nonneg _) hh

theorem small_or_band [NeZero q] (hs : Sieve (lattice B) a x n K) (hR : 0 < R)
    (hm : Clears n m) (hq : q ∈ Finset.Icc 2 ⌊R⌋₊)
    (hh : h ∈ Finset.Icc (-(q:ℤ)) q) (hc : IsCoprime h (q:ℤ)) (t : ℝ) :
    ‖mode B a x h q R (t-h/q) 0‖ ≤ factor d a * R^d * arcs d R m (R^2*t) := by
  have hf := factor_pos d hs.form.pos
  obtain ⟨h2,hq'⟩ := mem_Icc.mp hq
  by_cases hu : q ≤ m
  · rw [mode,hs.center_small hc (by omega) (hm q (by omega) hu),mul_zero,norm_zero]
    exact mul_nonneg (by positivity) (arcs_nonneg _ _ _ _)
  refine (center_estimate hs hc hR _).trans ?_
  rw [mul_assoc (factor d a * R^d),mul_sub]
  exact mul_le_mul_of_nonneg_left
    (kernel_le_arcs _ _ (mem_Icc.mpr ⟨by omega,hq'⟩) hh) (by positivity)

#print axioms kernel_le_arcs
#print axioms small_or_band
end Sharpness.Packing.Periodic.Circle
