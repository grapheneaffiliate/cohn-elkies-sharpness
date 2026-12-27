import Sharpness.LargeStrip
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Exploiting the forced zero at the center of the strip. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Mellin.Mirror
open Complex.HadamardThreeLines Filter
open scoped Topology

private def den (z : ℂ) := 1 - (z-1/2)^2/5
private def num (z : ℂ) := (5/8)*(1-(z-1/2)^2)

def removed (Z : ℂ → ℂ) (z : ℂ) := num z * dslope Z (1/2) z / den z

private theorem den_bound {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    (19/20:ℝ) ≤ ‖den z‖ := by
  change 0 ≤ z.re ∧ z.re ≤ 1 at hz
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [den,sq,Complex.mul_re]
  nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2),sq_nonneg z.im]

private theorem den_pos {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    0 < ‖den z‖ := lt_of_lt_of_le (by norm_num) (den_bound hz)

private theorem num_bound {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖num z‖ ≤ 6 * ‖den z‖ := by
  have he : num z = (25/8)*den z - 5/2 := by unfold num den; ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  norm_num
  linarith [den_bound hz]

private theorem edge_bound {z : ℂ} (hz : z.re = 0 ∨ z.re = 1) :
    ‖num z‖ ≤ ‖z-1/2‖ * ‖den z‖ := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm]
  have h4 := sq_nonneg (z.im^2)
  have h6 := sq_nonneg (z.im^3)
  have h2 := sq_nonneg z.im
  rcases hz with h|h <;>
    norm_num [num,den,Complex.sq_norm,Complex.normSq_apply,sq,Complex.mul_re,Complex.mul_im,h] <;>
    linarith only [h2,h4,h6]

private theorem mid_bound {z : ℂ} (hz : z.re = 1/2) :
    ‖den z‖ ≤ (8/5:ℝ)*‖num z‖ := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Complex.sq_norm,Complex.sq_norm]
  norm_num [num,den,Complex.sq_norm,Complex.normSq_apply,sq,Complex.mul_re,Complex.mul_im,hz]
  linarith only [sq_nonneg z.im,sq_nonneg (z.im^2)]

private theorem center_nhds : verticalClosedStrip 0 1 ∈ 𝓝 (1/2:ℂ) := by
  exact Complex.continuous_re.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (by norm_num) (by norm_num))

theorem removed_diff (Z : ℂ → ℂ) (hZ : DifferentiableOn ℂ Z (verticalClosedStrip 0 1)) :
    DifferentiableOn ℂ (removed Z) (verticalClosedStrip 0 1) := by
  have hd := (Complex.differentiableOn_dslope center_nhds).mpr hZ
  have hn : DifferentiableOn ℂ num (verticalClosedStrip 0 1) := by unfold num;fun_prop
  have he : DifferentiableOn ℂ den (verticalClosedStrip 0 1) := by unfold den;fun_prop
  exact (hn.mul hd).div he (fun z hz => norm_pos_iff.mp (den_pos hz))

private theorem dslope_norm {Z : ℂ → ℂ} (hz : Z (1/2) = 0) (z : ℂ) :
    ‖Z z‖ = ‖z-1/2‖ * ‖dslope Z (1/2) z‖ := by
  rw [← norm_mul,← smul_eq_mul, sub_smul_dslope,hz,sub_zero]

theorem removed_bdd (Z : ℂ → ℂ) (hz : Z (1/2) = 0)
    (hZ : DifferentiableOn ℂ Z (verticalClosedStrip 0 1))
    (hB : BddAbove ((norm ∘ Z) '' verticalClosedStrip 0 1)) :
    BddAbove ((norm ∘ removed Z) '' verticalClosedStrip 0 1) := by
  obtain ⟨C,hC⟩ := hB
  let M := ‖dslope Z (1/2) (1/2)‖ + 1
  have hd := continuousAt_dslope_same.mpr (hZ.differentiableAt center_nhds)
  have hN : ∀ᶠ z in 𝓝 (1/2:ℂ), ‖dslope Z (1/2) z‖ < M :=
    hd.norm.eventually (gt_mem_nhds (by unfold M;linarith))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨6*max M (C/δ),?_⟩
  rintro _ ⟨z,hz',rfl⟩
  have hr : ‖dslope Z (1/2) z‖ ≤ max M (C/δ) := by
    by_cases he : ‖z-1/2‖ < δ
    · exact le_max_of_le_left (le_of_lt (hδ' (by rwa [Metric.mem_ball,dist_eq_norm])))
    apply le_max_of_le_right
    rw [le_div_iff₀ hδ,mul_comm]
    apply (mul_le_mul_of_nonneg_right (not_lt.mp he) (norm_nonneg _)).trans
    rw [← dslope_norm hz]
    exact hC ⟨z,hz',rfl⟩
  change ‖removed Z z‖ ≤ _
  rw [removed,norm_div,norm_mul,div_le_iff₀ (den_pos hz')]
  calc
    _ ≤ (6*‖den z‖)*max M (C/δ) := mul_le_mul (num_bound hz') hr (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem removed_edge {Z : ℂ → ℂ} (hz : Z (1/2) = 0) {z : ℂ} (he : z.re = 0 ∨ z.re = 1) :
    ‖removed Z z‖ ≤ ‖Z z‖ := by
  have hs : z ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ z.re ∧ z.re ≤ 1
    rcases he with h|h <;> rw [h] <;> norm_num
  rw [removed,norm_div,norm_mul,div_le_iff₀ (den_pos hs),dslope_norm hz]
  exact (mul_le_mul_of_nonneg_right (edge_bound he) (norm_nonneg _)).trans_eq (by ring)

theorem removed_middle {Z : ℂ → ℂ} (hz : Z (1/2) = 0) {z : ℂ} (he : z.re = 1/2) :
    ‖Z z‖ ≤ 8/5 * |z.im| * ‖removed Z z‖ := by
  have hs : z ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ z.re ∧ z.re ≤ 1
    rw [he];norm_num
  have hw : ‖z-1/2‖ = |z.im| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),Complex.sq_norm,sq_abs]
    norm_num [Complex.sq_norm,Complex.normSq_apply,he,sq]
  rw [dslope_norm hz,hw,removed,norm_div,norm_mul,← mul_div_assoc,le_div_iff₀ (den_pos hs)]
  exact (mul_le_mul_of_nonneg_left (mid_bound he) (by positivity)).trans_eq (by ring)

#print axioms removed_diff
#print axioms removed_bdd
#print axioms removed_edge
#print axioms removed_middle
end Sharpness.Mellin.Mirror
