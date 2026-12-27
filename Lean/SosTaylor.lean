import SosDual
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! An even Taylor polynomial bounds the exponential above to the left
of zero and below to the right. Coefficients remain integral after scaling. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096
namespace Sharpness.Packing.CdLS

noncomputable def T : ℕ → ℝ → ℝ
  | 0,_ => 1
  | n+1,x => (n+1:ℝ) * T n x + x^(n+1)

theorem T_zero (n : ℕ) : T n 0 = (n.factorial:ℝ) := by
  induction n with
  | zero => simp [T]
  | succ n ih => simp [T,ih,Nat.factorial_succ]

theorem T_deriv (n : ℕ) (x : ℝ) : HasDerivAt (T n) (T n x - x^n) x := by
  induction n with
  | zero => simpa [T] using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    have h := (ih.const_mul (n+1:ℝ)).add ((hasDerivAt_id' x).pow (n+1))
    convert h using 1
    · funext y; simp [T]
    · simp only [T,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      ring

theorem T_antitone {n : ℕ} (hn : Even n) : Antitone (fun x => T n x * Real.exp (-x)) := by
  refine antitone_of_hasDerivAt_nonpos (f':=fun x => -(x^n * Real.exp (-x))) ?_ ?_
  · intro x
    have h := (T_deriv n x).fun_mul (hasDerivAt_id' x).neg.exp
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  · intro x
    exact neg_nonpos.mpr (mul_nonneg (hn.pow_nonneg x) (Real.exp_pos _).le)

theorem T_left {n : ℕ} (hn : Even n) {x : ℝ} (hx : x ≤ 0) :
    (n.factorial:ℝ) * Real.exp x ≤ T n x := by
  have h := T_antitone hn hx
  simp only [T_zero,neg_zero,Real.exp_zero,mul_one,Real.exp_neg,← div_eq_mul_inv] at h
  exact (le_div_iff₀ (Real.exp_pos x)).mp h

theorem T_right {n : ℕ} (hn : Even n) {x : ℝ} (hx : 0 ≤ x) :
    T n x ≤ (n.factorial:ℝ) * Real.exp x := by
  have h := T_antitone hn hx
  simp only [T_zero,neg_zero,Real.exp_zero,mul_one,Real.exp_neg,← div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.exp_pos x)).mp h

def tay {R : Type} [Mul R] [Add R] (η : ℤ → R) (x : R) : ℕ → R × R
  | 0 => (η 1, η 1)
  | n+1 =>
    let p := tay η x n
    let y := p.2 * x
    (η (((n:ℤ)+1)*S)*p.1 + y, y)

theorem good_tay {d w n : ℕ} {v : Fin d → ℝ} {p : Code} {x : ℝ} (h : Good w n v p x)
    (m : ℕ) :
    Good w n v (tay cst p m).1 (tay iR x m).1 ∧
    Good w n v (tay cst p m).2 (tay iR x m).2 := by
  induction m with
  | zero => exact ⟨good_cst 1,good_cst 1⟩
  | succ m ih =>
    exact ⟨((good_cst _).mul ih.1).add (ih.2.mul h),ih.2.mul h⟩

theorem tay_real (x : ℝ) (n : ℕ) :
    (tay iR x n).1 = iR S ^ n * T n (x/iR S) ∧ (tay iR x n).2 = x^n := by
  have hs := scale_pos.ne'
  induction n with
  | zero => simp [tay,T,iR]
  | succ n ih =>
    rw [tay]
    refine ⟨?_,by simp [ih.2,pow_succ]⟩
    simp only [ih.1,ih.2,T,div_pow]
    rw [show iR (((n:ℤ)+1)*S) = (n+1:ℝ)*iR S by unfold iR;push_cast;rfl]
    field_simp
    ring

#print axioms T_left
#print axioms T_right
#print axioms tay_real
#print axioms good_tay
end Sharpness.Packing.CdLS
