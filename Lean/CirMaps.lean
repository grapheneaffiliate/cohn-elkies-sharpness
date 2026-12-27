import CirRuns

/-! Transport between integral quadratic form coordinates and squared Euclidean lengths. -/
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

variable {Z V : ℝ → Prop} {u : ℕ → ℝ} {D H : ℝ}

theorem mul_mesh (ha : 0 < a) (hu : Mesh u A) : Mesh (fun i => a*u i) (a*A) := by
  refine ⟨mul_pos ha hu.first,fun _ _ h => mul_lt_mul_of_pos_left (hu.strict h) ha,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := hu.unbounded (x/a)
    exact ⟨i,(div_le_iff₀' ha).mp hi⟩
  intro i
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hu.gap i) ha.le

theorem Chain.scale (h : Chain Z A r b) (hr : 0 < r) (ha : 0 < a)
    (hz : ∀ t, 0 < t → Z t → V (a*t)) : Chain V (a*A) (a*r) (a*b) := by
  induction h with
  | start h => exact .start (hz _ hr h)
  | push s lt gap h ih =>
    refine .push ih (mul_lt_mul_of_pos_left lt ha) ?_ (hz _ ((hr.trans_le s.ends.2.2).trans lt) h)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left gap ha.le

theorem Pattern.scale (h : Pattern Z A D) (ha : 0 < a)
    (hz : ∀ t, 0 < t → Z t → V (a*t)) : Pattern V (a*A) (a*D) := by
  obtain ⟨H,u,hH,hu,hp⟩ := h.partition
  obtain ⟨v,hv,hv'⟩ := h.fine
  refine ⟨⟨mul_pos ha h.pos,mul_le_mul_of_nonneg_left h.gap ha.le,
    a*H,_,mul_pos ha hH,mul_mesh ha hu,?_⟩,_,mul_mesh ha hv,fun j =>
      hz _ (hv.first.trans_le (hv.strict.monotone (Nat.zero_le j))) (hv' j)⟩
  intro i
  obtain ⟨h₁,t,h₂,h₃,h₄⟩ := hp i
  have h₀ := hu.first.trans_le (hu.strict.monotone (Nat.zero_le i))
  refine ⟨hz _ h₀ h₁,a*t,mul_lt_mul_of_pos_left h₂ ha,?_,h₄.scale (h₀.trans h₂) ha hz⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h₃ ha.le

theorem chain_grid (hd : 0 < D) (hl : D < A) (n : ℕ)
    (hz : Z (a+D)) (hh : ∀ j : ℕ, Z (a+A*(j+1))) :
    Chain Z A (a+D) (a+A*((n:ℝ)+1)) := by
  induction n with
  | zero =>
    refine .push (.start hz) (by norm_num;linarith) (by norm_num;linarith) (hh 0)
  | succ n ih =>
    refine .push ih ?_ ?_ (hh _)
    · rw [Nat.cast_succ];linarith [hd.trans hl]
    rw [Nat.cast_succ];linarith

#print axioms Chain.scale
#print axioms Pattern.scale
#print axioms chain_grid
end Sharpness.Packing.Periodic.Circle
