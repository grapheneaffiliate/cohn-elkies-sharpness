import CirArcs

/-! The integral of the rational majorant is controlled by a convergent numerical tail. -/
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

def size (d : ℕ) := ∫ u, ‖kernel d u‖

theorem size_nonneg (d : ℕ) : 0 ≤ size d := integral_nonneg fun _ => norm_nonneg _

theorem band_int (hd : 5 ≤ d) (R : ℝ) (q : ℕ) : Integrable (band d R q) := by
  apply Integrable.const_mul
  exact integrable_finsetSum _ fun h _ => (kernel_int hd).norm.comp_sub_right _

theorem arcs_int (hd : 5 ≤ d) (R : ℝ) (m : ℕ) : Integrable (arcs d R m) :=
  integrable_finsetSum _ fun _ _ => band_int hd _ _

theorem band_mass (hd : 5 ≤ d) (R : ℝ) (hq : 0 < q) :
    ∫ u, band d R q u ≤ 3*size d * (q:ℝ)^(1-nu d) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have ht (h : ℤ) (_ : h ∈ Finset.Icc (-(q:ℤ)) q) :=
    (kernel_int hd).norm.comp_sub_right (R^2*(h/q))
  unfold band
  rw [integral_const_mul,integral_finsetSum _ ht]
  have he (h : ℤ) : ∫ u, ‖kernel d (u-R^2*(h/q))‖ = size d :=
    integral_sub_right_eq_self (fun u => ‖kernel d u‖) _
  have hc : (Finset.Icc (-(q:ℤ)) q).card ≤ 3*q := by rw [Int.card_Icc];omega
  simp only [he,sum_const,nsmul_eq_mul]
  rw [sub_eq_add_neg,Real.rpow_add hq',Real.rpow_one]
  have hl := size_nonneg d
  calc
    _ ≤ (q:ℝ)^(-nu d) * ((3*q)*size d) := by
      gcongr
      exact_mod_cast hc
    _ = _ := by ring

theorem arcs_mass (hd : 5 ≤ d) (R : ℝ) (m : ℕ) :
    ∫ u, arcs d R m u ≤ 3*size d * ∑ q ∈ Finset.Icc (m+1) ⌊R⌋₊, (q:ℝ)^(1-nu d) := by
  unfold arcs
  rw [integral_finsetSum _ (fun q _ => band_int hd R q),mul_sum]
  refine sum_le_sum fun q hq => band_mass hd R ?_
  have := (mem_Icc.mp hq).1
  omega

#print axioms band_int
#print axioms arcs_int
#print axioms band_mass
#print axioms arcs_mass
end Sharpness.Packing.Periodic.Circle
