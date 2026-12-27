import Sharpness.ThetaExchange
import Sharpness.MinTheta

/-! Absolute evaluation of a real power series at a complex argument. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open PowerSeries Finset Complex
open scoped Real
namespace Sharpness.Packing.Asym
local notation "S" => PowerSeries ℝ
variable {a b q : ℂ} {X Y : S}

def Evaluates (X : S) (q a : ℂ) := HasSum (fun n => (X.coeff n : ℂ)*q^n) a

theorem eval_group {ι : Type*} (m : ι → ℕ) (w : ι → ℝ)
    (h : HasSum (fun i => (w i:ℂ)*q^(m i)) a) (he : ∀ n, mass m w n = X.coeff n) :
    Evaluates X q a := by
  refine (h.tsum_fiberwise m).congr_fun ?_
  intro n
  rw [← he n,mass,Complex.ofReal_tsum,← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [show m i = n from i.property]

theorem Evaluates.mul (hx : Evaluates X q a) (hy : Evaluates Y q b) :
    Evaluates (X*Y) q (a*b) := by
  unfold Evaluates at *
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    hx.summable.norm hy.summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    hx.summable.norm hy.summable.norm,hx.tsum_eq,hy.tsum_eq] at hs
  refine hs.congr_fun ?_
  intro n
  simp only [coeff_mul,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hn : p.1+p.2 = n := mem_antidiagonal.mp hp
  rw [← hn,pow_add]
  ring

theorem Evaluates.pow (hx : Evaluates X q a) (n : ℕ) : Evaluates (X^n) q (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    refine (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun ?_
    intro n
    by_cases hn : n = 0 <;> simp [hn,coeff_one]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul hx

def poly (h : ℕ) (w : ℕ → ℝ) (x y : ℂ) : ℂ :=
  ∑ i ∈ range (h+1), (w i:ℂ)*x^(h-i)*y^i

theorem Evaluates.poly (hx : Evaluates X q a) (hy : Evaluates Y q b)
    (w : ℕ → ℝ) (h : ℕ) : Evaluates (homogeneous h w X Y) q (Asym.poly h w a b) := by
  have hs := hasSum_sum (s:=range (h+1)) (f := fun i j =>
      (w i:ℂ) * (↑((X^(h-i)*Y^i).coeff j) * q^j))
    (a := fun i => (w i:ℂ) * (a^(h-i)*b^i))
    (fun i _ => (HasSum.mul_left (w i:ℂ) ((hx.pow (h-i)).mul (hy.pow i))))
  unfold Asym.poly
  simp only [← mul_assoc] at hs
  refine hs.congr_fun ?_
  intro n
  simp [homogeneous,sum_mul,mul_assoc]

#print axioms eval_group
#print axioms Evaluates.mul
#print axioms Evaluates.pow
#print axioms Evaluates.poly
end Sharpness.Packing.Asym
