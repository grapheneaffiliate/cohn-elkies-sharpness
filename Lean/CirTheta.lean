import CirCenter
import CirPrepare

/-! The damped theta series and its exact normalization at a rational center. -/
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

def Z (u : ℝ) : ℂ := 1 - 2 * π * Complex.I * (u:ℂ)

def param (a R t : ℝ) (q : ℕ) : ℂ :=
  ((a/2 * ((q:ℝ)/R)^2 : ℝ) : ℂ) * Z (R^2*t)

def term (a R t : ℝ) (x : Space d) : ℂ :=
  (Real.exp (-(Q a x / R^2)) : ℂ) * wave (t*Q a x)

def theta (L : Submodule ℤ (Space d)) (a : ℝ) (x : Space d) (R t : ℝ) : ℂ :=
  ∑' y : L, term a R t (x+(y:Space d))

theorem Z_re (u : ℝ) : (Z u).re = 1 := by simp [Z]

theorem Z_ne (u : ℝ) : Z u ≠ 0 := by
  intro h
  have ht := Z_re u
  simp [h] at ht

theorem param_re (a R t : ℝ) (q : ℕ) :
    (param a R t q).re = a/2 * ((q:ℝ)/R)^2 := by
  rw [param,Complex.mul_re,Complex.ofReal_re,Z_re,Complex.ofReal_im,mul_one,zero_mul,sub_zero]

theorem param_pos (ha : 0 < a) (hR : 0 < R) (t : ℝ) (q : ℕ) [NeZero q] :
    0 < (param a R t q).re := by
  rw [param_re]
  have hq := NeZero.pos q
  positivity

theorem term_norm (a R t : ℝ) (x : Space d) :
    ‖term a R t x‖ = Real.exp (-(Q a x / R^2)) := by
  rw [term,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem term_add (a R t u : ℝ) (x : Space d) :
    term a R (t+u) x = wave (t*Q a x)*term a R u x := by
  rw [term,add_mul,wave_add,term];ring

theorem term_smul (a R t : ℝ) (hR : 0 < R) (q : ℕ) (x : Space d) :
    term a R t (q • x) = gaussian (param a R t q) x := by
  rw [term,← Nat.cast_smul_eq_nsmul ℝ,Q_smul,Q,wave,gaussian,Complex.ofReal_exp,
    ← Complex.exp_add,param,Z]
  congr 1
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp
  ring

theorem term_summable [DiscreteTopology L] (ha : 0 < a) (hR : 0 < R) (x : Space d) (t : ℝ) :
    Summable (fun y : L => term a R t (x+(y:Space d))) := by
  apply (gaussian_shift_summable L _ (param_pos ha hR t 1) x).congr
  intro y
  rw [← term_smul _ _ _ hR,one_smul,add_comm]

#print axioms param_pos
#print axioms term_smul
#print axioms term_summable
end Sharpness.Packing.Periodic.Circle
