import ExpUniform

/-! A bounded directional derivative preserves half the amplitude on a ball of proportional radius. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {α β p q : ℝ}
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem segment_bound (h : Side g f) {M : ℝ}
    (hm : ∀ e : Space d, ‖e‖ ≤ 1 → ∀ n ≤ 3, ∀ x, |D e g n x| ≤ M)
    (hr : 0 < r) (hz : z ∈ ball x r) : |(f z).re-(f x).re| ≤ M*r := by
  let e : Space d := r⁻¹ • (z-x)
  have he : ‖e‖ ≤ 1 := by
    rw [mem_ball,dist_eq_norm] at hz
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hr,mul_one]
    exact hz.le
  have hh := (regular h).jet he x
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope _ _ hr hh.cw.continuousOn
    (fun t _ => hh.first t)
  have hl : line x e r = z := by
    unfold line e
    rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
  have h₀ : line x e 0 = x := by simp [line]
  rw [hl,h₀,D_zero h,D_zero h,sub_zero] at ht
  have hc := hm e he 1 (by decide) (line x e t)
  rw [ht,abs_div,abs_of_pos hr,div_le_iff₀ hr] at hc
  exact hc

theorem amplitude (h : Side f g) (h' : Side g f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Space d, ‖f x‖/(2*M) ≤ 1 ∧
      ∀ z ∈ ball x (‖f x‖/(2*M)), ‖f x‖/2 ≤ ‖f z‖ := by
  obtain ⟨M,hM,hm⟩ := (regular h').bound
  have he (x) : |(f x).re| = ‖f x‖ := abs_of_real _ (h.real _)
  refine ⟨M,hM,fun x => ?_⟩
  have hu := hm 0 (by simp) 0 (by decide) x
  rw [D_zero h',he] at hu
  refine ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  intro z hz
  have hr := dist_nonneg.trans_lt (mem_ball.mp hz)
  have ht := segment_bound h' hm hr hz
  rw [show M*(‖f x‖/(2*M)) = ‖f x‖/2 by field_simp] at ht
  have hl := abs_sub_abs_le_abs_sub (f x).re (f z).re
  rw [he,he,abs_sub_comm] at hl
  linarith only [ht,hl]


#print axioms segment_bound
#print axioms amplitude
end Sharpness.Packing.Window
