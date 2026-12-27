import Sharpness.Why
import Sharpness.DilationTail

/-!
# Pass from identities on the full series to the dimension test

All four untruncated summation identities at unit scale are inputs.
The third one is needed only for differences with zero constant term.
The independent identity on dilations is used away from the endpoint.
-/

set_option autoImplicit false
noncomputable section
namespace Sharpness.JetRank
open Finset

def values (F : ℝ → ℝ) : Vector := fun i => (F (2*i) : ℂ)
def slopes (F H : ℝ → ℝ) : Vector := values (deriv F) + values (deriv H)

def SeriesRows (k : ℕ) (X Y P : Vector) : Prop :=
  (∀ b c, 4*b+6*c=k →
    HasSum (fun i => qcoef 0 b c i * (X-Y) i) 0) ∧
  (∀ b c, 4*b+6*c=k →
    HasSum (fun i => 2 * (qcoef 0 b c i * timesIndex P i) +
      k * (qcoef 0 b c i * Y i)) 0) ∧
  (∀ b c a d, 4*b+6*c=k+2 → 4*a+6*d=k+2 →
    HasSum (fun i => (modularCoeff b c i - modularCoeff a d i) * P i) 0) ∧
  (∀ b c, 4*b+6*c+2=k →
    HasSum (fun i =>
      qcoef 0 b c i * timesIndex (timesIndex P) i +
      ((k:ℂ)-1) * (qcoef 0 b c i * timesIndex Y i) +
      (((k:ℂ)-1)*((k:ℂ)-2)/24) * (qcoef 1 b c i * (X-Y) i)) 0)

private theorem cut_sum (l : ℕ) {x : Vector} (h : HasSum x 0) (hz : ∀ i ≥ l, x i = 0) :
    ∑ i ∈ range l, x i = 0 := by
  have hh : HasSum x (∑ i ∈ range l, x i) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => hz i (by simpa using hi))
  exact hh.unique h

theorem truncate_rows {k l : ℕ} {X Y P : Vector} (h : SeriesRows k X Y P)
    (hx : ∀ i ≥ l, X i = 0) (hy : ∀ i ≥ l, Y i = 0)
    (hp : ∀ i > l, P i = 0) : FourRows k l X Y P := by
  have hsub (i : ℕ) (hi : l ≤ i) : (X-Y) i = 0 := by
    simp [hx i hi, hy i hi]
  refine ⟨fun b c hw => cut_sum l (h.1 b c hw) (fun i hi => by simp [hsub i hi]),
    ?_,?_,?_⟩
  · intro b c hw
    have hr := cut_sum (l+1) (h.2.1 b c hw) (fun i hi => by
      simp [timesIndex, hp i (by omega), hy i (by omega)])
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_succ
      (fun i => qcoef 0 b c i * Y i), hy l le_rfl, mul_zero, add_zero] at hr
    exact hr
  · intro b c a d hb ha
    exact cut_sum (l+1) (h.2.2.1 b c a d hb ha) (fun i hi => by simp [hp i (by omega)])
  · intro b c hw
    have hr := cut_sum (l+1) (h.2.2.2 b c hw) (fun i hi => by
      simp [timesIndex, hp i (by omega), hy i (by omega), hsub i (by omega)])
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_range_succ (fun i => qcoef 0 b c i * timesIndex Y i),
      sum_range_succ (fun i => qcoef 1 b c i * (X-Y) i),
      hsub l le_rfl, show timesIndex Y l = 0 by simp [timesIndex, hy l le_rfl],
      mul_zero, mul_zero, add_zero, add_zero] at hr
    exact hr

/-- The untruncated modular identities, including the cusp relation,
are separate inputs from the almost-everywhere dilation identity. -/
structure Endpoint (d : ℕ) (b : ℝ) (A : ℕ → ℝ) (F H : ℝ → ℝ) : Prop where
  data : Dilation.Data d (d/24+1) b A F H
  diffF : ∀ i : ℕ, d/24+1 < i → DifferentiableAt ℝ F (2*i)
  diffH : ∀ i : ℕ, d/24+1 ≤ i → DifferentiableAt ℝ H (2*i)
  rows : SeriesRows (d/2) (values F) (values H) (slopes F H)

theorem Endpoint.compatible {d : ℕ} {b : ℝ} {A : ℕ → ℝ} {F H : ℝ → ℝ}
    (h : Endpoint d b A F H) : Compatible d := by
  refine ⟨values F, values H, slopes F H, ?_, truncate_rows h.rows ?_ ?_ ?_⟩
  · simp [values, h.data.h0]
  · intro i hi
    simp [values, (h.data.zeros hi).1]
  · intro i hi
    simp [values, (h.data.zeros hi).2]
  · intro i hi
    obtain ⟨hy,hx⟩ := h.data.clamped hi.le (h.diffH _ hi.le) (h.diffF i)
    simp [values, slopes, hy.deriv, (hx hi).deriv]

#print axioms truncate_rows
#print axioms Endpoint.compatible

end Sharpness.JetRank
