import GeoGrow
import Mathlib.Analysis.SpecificLimits.Normed

/-! No exponential growth of contact balls of separated sets. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
open Finset
namespace Sharpness.Packing
open Angular
variable {d : ℕ} {r R a : ℝ} {f : Space d → ℂ} {s : Finset (Space d)} {x : Space d}

namespace Boundary
variable {δ B : ℝ} {t : Finset (Space d)}

theorem cap (hr : 0 < r) (s : Finset (Space d)) (hs : Separated r (s : Set (Space d)))
    (x : Space d) (n : ℕ) (h : ∀ y ∈ s, dist y x ≤ n*r) :
    (s.card : ℝ) ≤ (2*(n:ℝ)+1)^d := by
  let B := fun y : Space d => ball y (r/2)
  have hd : Set.PairwiseDisjoint (s : Set (Space d)) B := by
    intro y hy z hz hne
    exact ball_disjoint_ball (by rw [add_halves];exact hs hy hz hne)
  have hu : (⋃ y ∈ s, B y) ⊆ ball x (n*r+r/2) := by
    intro z hz
    obtain ⟨y,hy,hyz⟩ := Set.mem_iUnion₂.mp hz
    exact mem_ball.mpr (by linarith only [mem_ball.mp hyz,h y hy,dist_triangle z y x])
  have hv := measureReal_mono (μ:=volume) hu measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at hv
  have ht (z : Space d) (T : ℝ) (hp : 0 < T) :
      volume.real (ball z T) = T^d * vol d 1 := by
    rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ hp,
      show Module.finrank ℝ (Space d) = d by simp [Space],ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hl : 0 < n*r+r/2 := by positivity
  simp only [B,ht x _ hl,fun y => ht y _ (half_pos hr),sum_const,nsmul_eq_mul] at hv
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (r/2)^d)
  have hv' : (s.card:ℝ) * (r/2)^d ≤ (n*r+r/2)^d := by
    rw [← mul_assoc] at hv
    exact le_of_mul_le_mul_right hv (vpos d)
  rwa [← mul_pow,show (2*(n:ℝ)+1)*(r/2) = n*r+r/2 by ring]

theorem growth_limit (d : ℕ) (g : ℝ) (h : 1 < g) :
    ∃ n : ℕ, (2*(n:ℝ)+1)^d < g^n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d h
  obtain ⟨n,hn,h₁⟩ := ((ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / 3^d))).and
    (eventually_ge_atTop (1:ℕ))).exists
  have hx : 1 ≤ (n:ℝ) := by exact_mod_cast h₁
  have hg : 0 < g := by linarith
  refine ⟨n,lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (show 2*(n:ℝ)+1 ≤ 3*n by linarith) d) ?_⟩
  have hh := (div_lt_div_iff₀ (pow_pos hg n) (by positivity : (0:ℝ) < 3^d)).mp hn
  rwa [mul_pow,mul_comm ((3:ℝ)^d),← one_mul (g^n)]

#print axioms cap
#print axioms growth_limit
end Boundary
end Sharpness.Packing
