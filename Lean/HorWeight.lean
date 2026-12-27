import HorInherit

/-! A uniform summable majorant, by shell counting and a telescoping series. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

def wt (x : Space d) := 1/(1+‖x‖)^(d+2)
def scaleConst (r : ℝ) (d : ℕ) := ((1+r/2)/(r/2))^d

theorem wt_pos (x : Space d) : 0 < wt x := by unfold wt;positivity

theorem scaleConst_pos (hr : 0 < r) (d : ℕ) : 0 < scaleConst r d := by
  unfold scaleConst
  positivity

theorem shell_card (hr : 0 < r) (hs : Separated r (s : Set (Space d)))
    {u : ℝ} (hu : 1 ≤ u) (hb : ∀ x ∈ s, ‖x‖ ≤ u) :
    (s.card : ℝ) ≤ scaleConst r d * u^d := by
  have hh := separated_count (c:=0) hr hs (fun x hx => by rw [dist_zero_right];exact hb x hx)
    (zero_lt_one.trans_le hu)
  refine le_of_mul_le_mul_right ?_ (pow_pos (half_pos hr) d)
  rw [scaleConst,← mul_pow,← mul_pow,show (1+r/2)/(r/2)*u*(r/2)=(1+r/2)*u by field_simp]
  exact hh.trans (pow_le_pow_left₀ (by linarith)
    (by nlinarith only [hu,hr]) _)

def level (x : Space d) := ⌊‖x‖⌋₊

theorem shell_weight (hr : 0 < r) (hs : Separated r (s : Set (Space d))) (n : ℕ) :
    (∑ x ∈ s with level x = n, wt x) ≤ scaleConst r d * (1/(n+1:ℝ)^2) := by
  let t := s.filter (fun x => level x = n)
  have hm {x} (hx : x ∈ t) : (n:ℝ) ≤ ‖x‖ ∧ ‖x‖ < n+1 := by
    rw [← (mem_filter.mp hx).2]
    exact ⟨Nat.floor_le (norm_nonneg _),Nat.lt_floor_add_one _⟩
  have hsep : Separated r (t:Set (Space d)) :=
    fun _ hx _ hy => hs (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have hc := shell_card hr hsep (by simp : 1 ≤ (n+1:ℝ)) (fun _ hx => (hm hx).2.le)
  have h : (∑ x ∈ t, wt x) ≤ ∑ _x ∈ t, 1/(n+1:ℝ)^(d+2) :=
    sum_le_sum fun x hx => one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith only [(hm hx).1]) _)
  rw [sum_const,nsmul_eq_mul] at h
  refine (h.trans (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq ?_
  rw [pow_add]
  field_simp

theorem harmonic_step (n : ℕ) :
    1/((n:ℝ)+1)^2 ≤ 2*(1/((n:ℝ)+1)-1/(((n+1:ℕ):ℝ)+1)) := by
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  linarith

theorem total_weight (hr : 0 < r) (hs : Separated r (s : Set (Space d))) :
    (∑ x ∈ s, wt x) ≤ scaleConst r d * 2 := by
  let N := s.sup level + 1
  have hN (x) (hx : x ∈ s) : level x ∈ range N :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=level) hx))
  rw [← sum_fiberwise_of_maps_to hN]
  have hp := scaleConst_pos hr d
  refine (sum_le_sum (fun n _ => (shell_weight hr hs n).trans
    (mul_le_mul_of_nonneg_left (harmonic_step n) hp.le))).trans ?_
  rw [← mul_sum,← mul_sum,sum_range_sub']
  norm_num
  nlinarith only [mul_nonneg hp.le (by positivity : 0 ≤ ((N:ℝ)+1)⁻¹)]

#print axioms total_weight
end Sharpness.Packing.Horizon
