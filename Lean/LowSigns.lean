import LowError
import Sharpness.LiTarget

/-! Passing from a product cosine sum to signed integer vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Real
open Finset
namespace Sharpness.Packing.Li.Pack
variable {d n m : ℕ}

def pos (x : Grid n d) (u : Fin d → Bool) (i : Fin d) : ℤ :=
  if u i then ((x i).val:ℤ) else -((x i).val:ℤ)

theorem sign_average (x : Grid n d) (k : Fin d → Fin m) :
    ∑ u, Real.cos (angle m k (pos x u)) =
      (2:ℝ)^d * ∏ i, Real.cos (phaseVal m ((k i).val*(x i).val)) := by
  let a (i : Fin d) := phaseVal m ((k i).val*(x i).val)
  let t (i : Fin d) (b : Bool) := if b then a i else -a i
  let e (i : Fin d) (b : Bool) := Complex.exp ((t i b : ℂ) * Complex.I)
  have ha (i : Fin d) : ∑ b, e i b = ((2 * Real.cos (a i) : ℝ) : ℂ) := by
    simp [e,t,Complex.exp_ofReal_mul_I]
    ring
  have he (u : Fin d → Bool) :
      ∏ i, e i (u i) = Complex.exp ((angle m k (pos x u) : ℂ) * Complex.I) := by
    have ht : ∑ i, t i (u i) = angle m k (pos x u) := by
      rw [angle,mul_sum,sum_div]
      refine sum_congr rfl fun i _ => ?_
      cases hi : u i <;> simp [a,t,pos,hi,phaseVal,neg_div]
    unfold e
    rw [← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum,ht]
  have hs := Fintype.prod_sum (κ := fun _ => Bool) e
  simp_rw [ha,he] at hs
  rw [← Complex.ofReal_prod,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hs
  have hr := congrArg Complex.re hs.symm
  rw [Complex.re_sum,Complex.ofReal_re] at hr
  simpa only [Complex.exp_ofReal_mul_I_re] using hr

theorem signs_card (d : ℕ) : Fintype.card (Fin d → Bool) = 2^d := by
  simp

#print axioms sign_average
end Sharpness.Packing.Li.Pack
