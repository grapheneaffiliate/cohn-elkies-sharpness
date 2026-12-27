import SosDecode
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Two consequences of the digit tests. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Finset
namespace Sharpness.Packing.CdLS
open Li.Pack

variable {d n w k : ℕ} {v : Fin d → ℝ} {p : Code} {a : ℝ}

theorem deg_ok (hc : lowerCheck w n d k p = true) : p.deg < n := by
  simp only [lowerCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact hc.1.1.2

theorem Good.nonneg (h : Good w n v p a) (hv : ∀ i, 0 ≤ v i)
    (hc : lowerCheck w n d 0 p = true) : 0 ≤ a := by
  obtain ⟨f,hf,_,hz,ha⟩ := h.decode (deg_ok hc)
  rw [ha]
  refine sum_nonneg fun x _ => mul_nonneg ?_ (prod_nonneg fun i _ => pow_nonneg (hv i) _)
  have := lowerCheck_spec hc hf hz x
  simp only [Nat.cast_zero,neg_zero] at this
  exact_mod_cast this

theorem Good.nonpos (h : Good w n v p a) (hv : ∀ i, 0 ≤ v i)
    (hc : lowerCheck w n d 0 (-p) = true) : a ≤ 0 :=
  neg_nonneg.mp (h.neg.nonneg hv hc)

theorem Good.compact (h : Good w n v p a) {L : ℝ} (hL : 1 ≤ L) (hv : ∀ i, |v i| ≤ L)
    (hl : lowerCheck w n d k p = true) (hu : lowerCheck w n d k (-p) = true) :
    |a| ≤ (n:ℝ)^d * (k * L^(n-1)) := by
  have hD := deg_ok hl
  obtain ⟨f,hf,he,hz,ha⟩ := h.decode hD
  have hab (x : Grid n d) : |(f x:ℝ)| ≤ k := by
    have h₁ := lowerCheck_spec hl hf hz x
    have h₂ : -(k:ℤ) ≤ -f x := by
      refine lowerCheck_spec (f:=fun y => -f y) hu ?_ ?_ x
      · simp only [abs_neg]
        exact hf
      · change -p.z = _
        simp only [hz,ipack,neg_mul,sum_neg_distrib]
    have hh : |f x| ≤ (k:ℤ) := abs_le.mpr ⟨h₁,by omega⟩
    exact_mod_cast hh
  rw [ha]
  calc
    _ ≤ ∑ x, |(f x:ℝ) * mon v (fun j => (x j).val)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Grid n d, (k:ℝ) * L^(n-1) := by
      refine sum_le_sum fun x _ => ?_
      by_cases hm : p.deg < ∑ j, (x j).val
      · rw [he x hm,Int.cast_zero,zero_mul,abs_zero]
        have : 0 ≤ L := by linarith
        positivity
      rw [abs_mul]
      refine mul_le_mul (hab x) ?_ (abs_nonneg _) (by positivity)
      rw [mon,abs_prod]
      calc
        _ ≤ ∏ i, L ^ (x i).val := by
          refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _
        _ ≤ _ := by
          rw [prod_pow_eq_pow_sum]
          exact pow_le_pow_right₀ hL (by omega)
    _ = _ := by simp [Grid]

#print axioms Good.nonpos
#print axioms Good.compact
end Sharpness.Packing.CdLS
