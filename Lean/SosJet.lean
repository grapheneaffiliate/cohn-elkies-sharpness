import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A linear quadratic-coefficient operator on functions of one variable.
Only its restriction to polynomials will enter the proof. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Sharpness.Packing.CdLS.Jet
open Polynomial

def asFun : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) where
  toFun p r := Polynomial.eval r p
  map_add' p q := by ext; simp
  map_smul' s p := by ext; simp [Polynomial.smul_eq_C_mul]

theorem inverse_exists : ∃ g : (ℝ → ℝ) →ₗ[ℝ] ℝ[X], g ∘ₗ asFun = LinearMap.id := by
  apply LinearMap.exists_leftInverse_of_injective
  rw [LinearMap.ker_eq_bot]
  exact fun _ _ h => Polynomial.funext fun r => congrFun h r

def inv := Classical.choose inverse_exists
def quad : (ℝ → ℝ) →ₗ[ℝ] ℝ := (Polynomial.lcoeff ℝ 2).comp inv
theorem quad_eval (p : ℝ[X]) : quad (fun r => Polynomial.eval r p) = p.coeff 2 := by
  have hi : inv (asFun p) = p :=
    LinearMap.congr_fun (Classical.choose_spec inverse_exists) p
  change (inv (asFun p)).coeff 2 = _
  rw [hi]

def Has (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ p : ℝ[X], (∀ r, f r = Polynomial.eval r p) ∧
    p.coeff 0 = a ∧ p.coeff 1 = b ∧ p.coeff 2 = c

variable {f g : ℝ → ℝ} {a b c u v w : ℝ}

theorem Has.quad_eq (h : Has f a b c) : quad f = c := by
  obtain ⟨p,h,_,_,hc⟩ := h
  rw [funext h,quad_eval,hc]

theorem poly (a b c : ℝ) : Has (fun r => a+b*r+c*r^2) a b c := by
  refine ⟨C a+C b*X+C c*X^2,fun r => by simp,?_⟩
  simp [coeff_C]

theorem Has.mul (h : Has f a b c) (h' : Has g u v w) :
    Has (fun r => f r * g r) (a*u) (a*v+b*u) (a*w+b*v+c*u) := by
  obtain ⟨p,h,h0,h1,h2⟩ := h
  obtain ⟨q,k,k0,k1,k2⟩ := h'
  refine ⟨p*q,fun r => by simp only [h,k,eval_mul],?_⟩
  have h₁ : Finset.antidiagonal 1 = {(0,1),(1,0)} := by decide
  have h₂ : Finset.antidiagonal 2 = {(0,2),(1,1),(2,0)} := by decide
  simp [coeff_mul,h₁,h₂,h0,h1,h2,k0,k1,k2,add_assoc]

theorem Has.pow (h : Has f a b c) (n : ℕ) :
    Has (fun r => (f r)^n) (a^n) (n * a^(n-1) * b)
      (n * a^(n-1) * c + n * ((n:ℝ)-1)/2 * a^(n-2) * b^2) := by
  induction n with
  | zero => simpa using poly 1 0 0
  | succ n ih =>
    simp only [pow_succ (f _)]
    convert ih.mul h using 1
    · rw [pow_succ]
    · cases n with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]; ring
    · cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero => norm_num;ring
        | succ m => simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
            show m+1+1-2=m by omega,show m+1+1+1-2=m+1 by omega,pow_succ]; ring

#print axioms quad_eval
#print axioms Has.pow
end Sharpness.Packing.CdLS.Jet
