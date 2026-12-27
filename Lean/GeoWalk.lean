import GeoGrowth

/-! A walk of length at most n. Repeated vertices are allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

inductive Walk (r : ℝ) (s : Finset (Space d)) (x : Space d) : ℕ → Space d → Prop where
  | start : x ∈ s → Walk r s x 0 x
  | step {n : ℕ} {y z : Space d} : Walk r s x n y → z ∈ s →
      y = z ∨ dist y z = r → Walk r s x (n+1) z

variable {y z : Space d} {n m : ℕ}

theorem Walk.endpoints (h : Walk r s x n y) : x ∈ s ∧ y ∈ s := by
  induction h with
  | start hx => exact ⟨hx,hx⟩
  | step _ hz _ ih => exact ⟨ih.1,hz⟩

theorem Walk.lengthen (h : Walk r s x n y) (hl : n ≤ m) : Walk r s x m y := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih.step h.endpoints.2 (Or.inl rfl)

theorem Walk.join (h : Walk r s x n y) (k : Walk r s y m z) : Walk r s x (n+m) z := by
  induction k with
  | start _ => exact h
  | step _ hz he ih => exact ih.step hz he

theorem Walk.flip (h : Walk r s x n y) : Walk r s y n x := by
  induction h with
  | start hx => exact .start hx
  | @step n y z h hz he ih =>
    have hv : z = y ∨ dist z y = r := by rw [dist_comm,eq_comm (a:=z) (b:=y)];exact he
    have hh : Walk r s z 1 y := (Walk.start hz).step h.endpoints.2 hv
    rw [add_comm n 1]
    exact hh.join ih

theorem Walk.near (h : Walk r s x n y) (hr : 0 < r) : dist y x ≤ n*r := by
  induction h with
  | start _ => simp
  | @step n y z h hz he ih =>
    have h₁ : dist z y ≤ r := by
      rw [dist_comm]
      exact he.elim (fun e => by rw [e,dist_self];exact hr.le) le_of_eq
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith only [h₁,ih,dist_triangle z y x]

namespace Boundary

def steps (r : ℝ) (s : Finset (Space d)) (x : Space d) (n : ℕ) : Finset (Space d) := by
  classical
  exact s.filter (Walk r s x n)

theorem mem_steps : y ∈ steps r s x n ↔ Walk r s x n y := by
  classical
  rw [steps,mem_filter]
  exact ⟨And.right,fun h => ⟨h.endpoints.2,h⟩⟩

theorem steps_sub (h : n ≤ m) : steps r s x n ⊆ steps r s x m :=
  fun _ hy => mem_steps.mpr ((mem_steps.mp hy).lengthen h)

theorem steps_growth (hr : 0 < r) (hs : Separated r (s : Set (Space d))) (x : Space d) (n : ℕ) :
    ((steps r s x n).card : ℝ) ≤ (2*(n:ℝ)+1)^d :=
  cap hr _ (fun _ hy _ hz he => hs (mem_steps.mp hy).endpoints.2 (mem_steps.mp hz).endpoints.2 he)
    x n fun _ hy => (mem_steps.mp hy).near hr

#print axioms Walk.flip
#print axioms steps_growth
end Boundary
end Sharpness.Packing
