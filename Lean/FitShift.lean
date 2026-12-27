import FitOrbit

/-! A mesh-independent bound for all spatial translations. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}
variable {w : Space d → Space d} {a M : ℝ}
open Sharpness.Packing.Rigid.Localization

namespace State
variable (X : State d P)
open Extension

def K (P : Params) (d : ℕ) := Real.sqrt (stepConst d P) * (1/P.r + 1) + 1

theorem Kpos (P : Params) (d : ℕ) : 0 < K P d := by
  have h := P.hr
  unfold K
  positivity

theorem chain (x : Space d) (n : ℕ) :
    ‖X.orbit ((n:ℝ) • x) - X.orbit 0‖ ≤ n * ‖X.orbit x - X.orbit 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_smul,one_smul,add_comm ((n:ℝ) • x),add_mul,one_mul,add_comm
      ((n:ℝ) * ‖X.orbit x - X.orbit 0‖)]
    have h := X.stationary x 0 ((n:ℝ) • x)
    rw [zero_add] at h
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h.le ih)

theorem increment (x : Space d) :
    ‖X.orbit x - X.orbit 0‖ ≤ K P d * (‖x‖ + X.R⁻¹) := by
  have hR := X.pos
  have hr := P.hr
  let n := ⌊X.R * ‖x‖ / P.r⌋₊+1
  have hn : 0 < (n:ℝ) := by unfold n;positivity
  have h₁ : X.R * ‖x‖ / P.r < (n:ℝ) := by
    unfold n
    rw [Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  have h₂ : (n:ℝ) ≤ X.R * ‖x‖ / P.r+1 := by
    unfold n
    rw [Nat.cast_succ]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have he : X.R * ‖(n:ℝ)⁻¹ • x‖ ≤ P.r := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn]
    rw [div_lt_iff₀ hr] at h₁
    field_simp
    linarith only [h₁]
  have hh := X.chain ((n:ℝ)⁻¹ • x) n
  rw [smul_inv_smul₀ hn.ne'] at hh
  refine hh.trans ((mul_le_mul h₂ (X.micro _ he) (norm_nonneg _) (by positivity)).trans ?_)
  let A := Real.sqrt (stepConst d P)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  calc
    _ = A * (1/P.r * ‖x‖ + X.R⁻¹) := by unfold A;field_simp
    _ ≤ A * ((1/P.r + 1) * (‖x‖ + X.R⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      linarith only [show 0 ≤ (1/P.r)*X.R⁻¹ by positivity,norm_nonneg x]
    _ ≤ K P d * (‖x‖ + X.R⁻¹) := by
      change _ ≤ (A * _ + 1) * _
      linarith only [show 0 < X.R⁻¹ by positivity,norm_nonneg x]

theorem orbit_le (x y : Space d) :
    ‖X.orbit x - X.orbit y‖ ≤ K P d * (‖x-y‖ + X.R⁻¹) := by
  have h := X.stationary (x-y) 0 y
  rw [sub_add_cancel,zero_add] at h
  exact h.trans_le (X.increment _)

#print axioms orbit_le
end State
end Sharpness.Packing.Rigid
