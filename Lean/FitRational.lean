import FitAdd

/-! Homogeneity at rational multiples of any translation vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent
variable (X : ℕ → State d P)

def LinearAt (x : Space d) (a : ℝ) :=
  Tendsto (fun i => D X i (a • x) - a • D X i x) both (𝓝 0)

variable (hr : Tendsto (fun n => (X n).R) atTop atTop)
include hr

theorem nat_line (x : Space d) (n : ℕ) : LinearAt X x n := by
  unfold LinearAt
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := (additive X hr ((n:ℝ) • x) x).add ih
    rw [zero_add] at h₁
    refine h₁.congr fun i => ?_
    rw [Nat.cast_succ,add_smul,one_smul,add_smul,one_smul]
    abel

theorem int_line (x : Space d) (m : ℤ) : LinearAt X x m := by
  cases m with
  | ofNat n => simpa using nat_line X hr x n
  | negSucc n =>
    have e : (Int.negSucc n : ℝ) = -((n+1:ℕ) : ℝ) := by simp
    rw [e]
    let t := ((n+1:ℕ) : ℝ)
    have h₁ := additive X hr (t • x) ((-t) • x)
    have e' : t • x + (-t) • x = 0 := by rw [neg_smul,add_neg_cancel]
    simp only [e',Dzero,zero_sub] at h₁
    have h₂ := h₁.neg.sub (show Tendsto (fun i => D X i (t • x) - t • D X i x) both
      (𝓝 0) from nat_line X hr x (n+1))
    rw [neg_zero,sub_zero] at h₂
    unfold LinearAt
    refine h₂.congr fun i => ?_
    change - -(D X i (t • x) + D X i (-t • x)) - _ =
      D X i (-t • x) - (-t) • D X i x
    rw [neg_neg,neg_smul,neg_smul]
    abel

theorem rat_line (x : Space d) (q : ℚ) : LinearAt X x q := by
  have h₁ := int_line X hr x q.num
  have h₂ := nat_line X hr ((q : ℝ) • x) q.den
  unfold LinearAt at h₁ h₂ ⊢
  have h₀ : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (q.den:ℝ) * (q:ℝ) = (q.num:ℝ) := by rw [Rat.cast_def];field_simp
  simp only [smul_smul,he] at h₂
  have h₃ := (h₁.sub h₂).const_smul ((q.den:ℝ)⁻¹)
  rw [sub_zero,smul_zero] at h₃
  refine h₃.congr fun i => ?_
  rw [sub_sub_sub_cancel_left,← he,mul_smul,← smul_sub,inv_smul_smul₀ h₀]

#print axioms rat_line
end Tangent
end Sharpness.Packing.Rigid
