import Sharpness.CESpectralTail
import Sharpness.CEOrthogonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# A modulus for normalized functions with tight Fourier mass

The bounded-frequency part is controlled by a chord length on the unit
circle. The remaining frequencies cost at most twice their absolute mass.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
open Filter Metric MeasureTheory
open scoped Topology FourierTransform SchwartzMap Real RealInnerProductSpace
noncomputable section
namespace Sharpness.Packing

variable {d : ℕ}

private theorem phase_modulus (w x y : Space d) :
    ‖phase w x - phase w y‖ ≤ 2*π*‖w‖ * dist x y := by
  have he : phase w x - phase w y = (phase w (x-y) - 1) * phase w y := by
    rw [sub_mul,one_mul,← phase_add_right,sub_add_cancel]
  have hu : ‖phase w y‖ = 1 := by simp [phase,Complex.norm_exp]
  rw [he,norm_mul,hu,mul_one,phase,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  calc
    _ = 2*π*‖⟪w,x-y⟫‖ := by
      rw [norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    _ ≤ 2*π*(‖w‖*‖x-y‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
    _ = _ := by rw [dist_eq_norm]; ring

/-- Explicit estimate for any cutoff, including the contribution of the tail. -/
theorem physical_modulus {f : 𝓢(Space d, ℂ)} (h : (∫ w, ‖𝓕 f w‖) ≤ 2)
    (hr : Function.IsRadial (f : Space d → ℂ)) {B : ℝ} (hB : 0 < B)
    (x y : Space d) :
    dist (f x) (f y) ≤ 4*π*B*dist x y + 2*highMass f B := by
  let g := 𝓕 f
  let S := (closedBall (0 : Space d) B)ᶜ
  let A := 2*π*B*dist x y
  have hA : 0 ≤ A := by unfold A; positivity
  have hS : MeasurableSet S := measurableSet_closedBall.compl
  have hi (z : Space d) : Integrable (fun w => phase w z * g w) := by
    refine g.integrable.norm.mono' ?_ (.of_forall fun w => ?_)
    · apply Continuous.aestronglyMeasurable
      unfold phase
      fun_prop
    · simp [phase,Complex.norm_exp]
  have repr (z : Space d) : f z = ∫ w, phase w z * g w := by
    have hfg : 𝓕 g = f := HalfMass.fourier_square hr
    conv_lhs => rw [← hfg]
    rw [SchwartzMap.fourier_coe,Real.fourier_eq']
    simp only [smul_eq_mul,phase]
  have hgi : Integrable (fun w => ‖g w‖) volume := g.integrable.norm
  have hlo := hgi.const_mul A
  have hhi := (hgi.indicator hS).const_mul 2
  rw [dist_eq_norm,repr x,repr y,← integral_sub (hi x) (hi y)]
  refine le_trans (norm_integral_le_of_norm_le (hlo.add hhi) ?_) ?_
  rotate_left
  · simp only [Pi.add_apply]
    rw [integral_add hlo hhi,integral_const_mul,integral_const_mul,integral_indicator hS]
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ A*2 := mul_le_mul_of_nonneg_left h hA
      _ = _ := by unfold A; ring
  · refine .of_forall fun w => ?_
    simp only [Pi.add_apply,← sub_mul,norm_mul]
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]
      have hnorm : ‖phase w x - phase w y‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        norm_num [phase,Complex.norm_exp]
      exact (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg hA (norm_nonneg _)))
    · rw [Set.indicator_of_notMem hw,mul_zero,add_zero]
      have hwB : ‖w‖ ≤ B := by simpa [S,mem_closedBall] using hw
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (phase_modulus w x y).trans (by unfold A; gcongr)

theorem physical_equicont {f : ℕ → 𝓢(Space d, ℂ)}
    (h : ∀ n, (∫ x, ‖𝓕 (f n) x‖) ≤ 2) (hr : ∀ n, Function.IsRadial (f n : Space d → ℂ))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, highMass (f n) B ≤ ε) :
    Equicontinuous (fun n => (f n : Space d → ℂ)) := by
  intro x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  obtain ⟨B,hB,hsmall⟩ := ht (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hsmall
  have head : EquicontinuousAt (fun i : Fin N => (f i : Space d → ℂ)) x :=
    equicontinuousAt_finite.mpr fun i => (f i).continuous.continuousAt
  have hfront := Metric.equicontinuousAt_iff_right.mp head ε hε
  have hk : 0 < 4*π*B := by positivity
  filter_upwards [hfront,ball_mem_nhds x (show 0 < ε/2/(4*π*B) by positivity)] with y hy hd
  intro n
  rcases lt_or_ge n N with hn | hn
  · exact hy ⟨n,hn⟩
  have hd' : 4*π*B*dist x y < ε/2 := by
    rw [dist_comm,mul_comm]
    exact (lt_div_iff₀ hk).mp (mem_ball.mp hd)
  exact (physical_modulus (h n) (hr n) hB x y).trans_lt (by linarith [hN n hn])

/-- Extract a radial limit in the topology of locally uniform convergence. -/
theorem physical_limit {f : ℕ → 𝓢(Space d, ℂ)}
    (h : ∀ n, (∫ x, ‖𝓕 (f n) x‖) ≤ 2) (hr : ∀ n, Function.IsRadial (f n : Space d → ℂ))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, highMass (f n) B ≤ ε) :
    ∃ F : Space d → ℂ, Continuous F ∧ Function.IsRadial F ∧ (∀ x, ‖F x‖ ≤ 2) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly (fun n => (f (φ n) : Space d → ℂ)) F atTop := by
  let P : ℕ → Space d → ℂ := fun n => f n
  let B := fun _ : Space d => closedBall (0 : ℂ) 2
  have heq : Equicontinuous P := physical_equicont h hr ht
  have hc : IsCompact (Set.univ.pi B) := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hm : ∀ᶠ n in atTop, P n ∈ Set.univ.pi B := by
    refine Eventually.of_forall fun n x _ => ?_
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    let g := 𝓕 (f n)
    have hx := Real.norm_fourier_le_integral_norm (g : Space d → ℂ) x
    unfold g at hx
    rw [← SchwartzMap.fourier_coe,HalfMass.fourier_square (hr n)] at hx
    exact hx.trans (h n)
  obtain ⟨F,hF,hcl⟩ := hc.exists_mapClusterPt_of_frequently hm.frequently
  obtain ⟨L,hL,htop⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hcont := htop.continuous_of_equicontinuous heq
  have ht' := tendsto_pi_nhds.mp htop
  have hrad : Function.IsRadial F := by
    intro x y hxy
    exact tendsto_nhds_unique (ht' x) ((ht' y).congr' (.of_forall fun n => (hr n hxy).symm))
  have hl : TendstoLocallyUniformly P F L := by
    apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε x
    have he : 0 < ε/3 := by positivity
    have hb := Metric.equicontinuousAt_iff_right.mp (heq x) _ he
    have hh : ∀ᶠ y in 𝓝 x, dist (F y) (F x) < ε/3 :=
      hcont.continuousAt.eventually (ball_mem_nhds _ he)
    refine ⟨{y | (∀ n, dist (P n x) (P n y) < ε/3) ∧ dist (F y) (F x)<ε/3}, hb.and hh,?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (ht' x) _ he] with n hn
    intro y hy
    obtain ⟨hxy,hy⟩ := hy
    rw [dist_comm] at hn
    linarith only [hy,hn,hxy n,dist_triangle (F y) (F x) (P n y),
      dist_triangle (F x) (P n x) (P n y)]
  let G : ℕ → C(Space d,ℂ) := fun n => ⟨P n,(f n).continuous⟩
  let g : C(Space d,ℂ) := ⟨F,hcont⟩
  have hg : Tendsto G L (𝓝 g) := ContinuousMap.tendsto_of_tendstoLocallyUniformly hl
  obtain ⟨φ,hφ,hconv⟩ := (hg.mapClusterPt.mono hL).tendsto_subseq
  refine ⟨F,hcont,hrad,?_,φ,hφ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hconv⟩
  intro x
  simpa only [B,mem_closedBall,dist_zero_right] using hF x (Set.mem_univ _)

#print axioms physical_modulus
#print axioms physical_equicont
#print axioms physical_limit
end Sharpness.Packing
