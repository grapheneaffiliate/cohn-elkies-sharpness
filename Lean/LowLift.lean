import LowSigns

/-! A single origin and independent signs on the nonzero support.
The weights are orbit totals, so repeated points split the same mass. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset
namespace Sharpness.Packing.Li.Pack
variable {d n m q : ℕ} [NeZero n] (F : Grid n d → ℕ)

abbrev Active := {x : Grid n d // x ≠ 0 ∧ F x ≠ 0}
abbrev Row := Option (Active F × (Fin d → Bool))

def coords : Row F → Fin d → ℤ
  | none => 0
  | some (x,u) => pos x.val u

def weights (s : ℝ) : Row F → ℝ
  | none => s * F 0
  | some (x,_) => s / 2^d * F x.val

theorem lift_sum (s : ℝ) (g : (Fin d → ℤ) → ℝ) :
    ∑ a, weights F s a * g (coords F a) =
    s / 2^d * ∑ x, (F x:ℝ) * ∑ u, g (pos x u) := by
  classical
  let H : Grid n d → ℝ := fun x => s / 2^d * (F x:ℝ) * ∑ u, g (pos x u)
  have h0 : H 0 = s * F 0 * g 0 := by
    have hz (u : Fin d → Bool) : pos (0 : Grid n d) u = 0 := by funext i; simp [pos]
    simp only [H,hz,sum_const,card_univ,signs_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have hsum : ∑ x, H x = H 0 + ∑ a : Active F, H a.val := by
    rw [← add_sum_erase _ H (mem_univ (0 : Grid n d))]
    congr 1
    rw [← sum_subtype (p:=fun x => x ≠ 0 ∧ F x ≠ 0)
      (univ.filter (fun x => x ≠ 0 ∧ F x ≠ 0)) (by simp) H]
    symm
    apply sum_subset
    · simp only [subset_iff,mem_filter,mem_erase]
      exact fun _ h => ⟨h.2.1,h.1⟩
    · intro x hx he
      have hn : x ≠ 0 := (mem_erase.mp hx).1
      have hF : F x = 0 := by simpa [hn] using he
      simp [H,hF]
  rw [Fintype.sum_option,Fintype.sum_prod_type,mul_sum]
  simp_rw [← mul_assoc]
  change _ = ∑ x, H x
  rw [hsum,h0]
  simp only [weights,coords,H,mul_sum]

theorem total_weight (s : ℝ) : (∑ a, weights F s a) = s * (∑ x, (F x:ℝ)) := by
  have h := lift_sum F s (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,signs_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← sum_mul] at h
  rw [h]
  field_simp

theorem fourier_nonneg (s : ℝ) (hs : 0 ≤ s) (k : Fin d → Fin m)
    (hu : 0 ≤ ∑ x, (F x:ℝ) * ∏ i, Real.cos (phaseVal m ((k i).val*(x i).val))) :
    0 ≤ ∑ a, weights F s a * Real.cos (angle m k (coords F a)) := by
  rw [lift_sum F s (fun x => Real.cos (angle m k x))]
  refine mul_nonneg (by positivity) ?_
  simp_rw [sign_average, ← mul_assoc, mul_comm _ ((2:ℝ)^d), mul_assoc]
  rw [← mul_sum]
  exact mul_nonneg (by positivity) hu

#print axioms lift_sum
#print axioms fourier_nonneg
end Sharpness.Packing.Li.Pack
