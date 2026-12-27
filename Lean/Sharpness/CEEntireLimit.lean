import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Sequential compactness of entire functions under a common exponential bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Metric Filter Topology
namespace Sharpness.Packing

variable {C D : ℝ}

private theorem local_lipschitz (F : ℕ → ℂ → ℂ)
    (hd : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ n z, ‖F n z‖ ≤ C * Real.exp (D * ‖z‖)) (x : ℂ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n y, dist y x < 1 → dist (F n y) (F n x) ≤ K * dist y x := by
  let B := fun z : ℂ => C * Real.exp (D * ‖z‖)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall x 2).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) (f:=B) (by unfold B; fun_prop)
  let K := |B z| + 1
  refine ⟨K,by unfold K; positivity,?_⟩
  intro n y hy
  have hderiv (u : ℂ) (hu : u ∈ ball x 1) : ‖deriv (F n) u‖ ≤ K := by
    rw [← div_one K]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd n).diffContOnCl
    intro v hv
    have hv' : v ∈ closedBall x 2 := mem_closedBall.mpr (by
      linarith only [dist_triangle v u x,mem_sphere.mp hv,mem_ball.mp hu])
    exact (hb n v).trans ((hz hv').trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one)))
  rw [dist_eq_norm,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => hd n u)
    hderiv (convex_ball _ _) (mem_ball_self one_pos) (mem_ball.mpr hy)

private theorem entire_uniform {L : Filter ℕ} [L.NeBot] {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hd : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ n z, ‖F n z‖ ≤ C * Real.exp (D * ‖z‖)) (hl : Tendsto F L (𝓝 f)) :
    TendstoLocallyUniformly F f L := by
  have ht := tendsto_pi_nhds.mp hl
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε x
  obtain ⟨K,hK,h⟩ := local_lipschitz F hd hb x
  have he : 0 < ε/3 := by positivity
  refine ⟨ball x (min 1 (ε/3/K)),ball_mem_nhds _ (by positivity),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (ht x) _ he] with n hn
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp (mem_ball.mp hy)
  have hK' : K * dist y x < ε/3 := by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hy₂
  have hlim : dist (f y) (f x) ≤ K * dist y x :=
    le_of_tendsto ((ht y).dist (ht x)) (Eventually.of_forall fun i => h i y hy₁)
  have hy' := h n y hy₁
  rw [dist_comm (F n x)] at hn
  rw [dist_comm (F n y)] at hy'
  linarith only [hlim,hn,hy',hK',dist_triangle (f y) (f x) (F n y),
    dist_triangle (f x) (F n x) (F n y)]

theorem entire_limit (F : ℕ → ℂ → ℂ) (hd : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ n z, ‖F n z‖ ≤ C * Real.exp (D * ‖z‖)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, ‖f z‖ ≤ C * Real.exp (D * ‖z‖)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoLocallyUniformly (F ∘ φ) f atTop := by
  let B := fun z : ℂ => closedBall (0 : ℂ) (C * Real.exp (D * ‖z‖))
  have hc : IsCompact (Set.univ.pi B) := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hm : ∀ᶠ n in atTop, F n ∈ Set.univ.pi B := by
    refine Eventually.of_forall fun n z _ => ?_
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hb n z)
  obtain ⟨f,hf,hcl⟩ := hc.exists_mapClusterPt_of_frequently hm.frequently
  obtain ⟨L,hL,ht⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hl := entire_uniform hd hb ht
  have hdf : Differentiable ℂ f := differentiableOn_univ.mp
    ((tendstoLocallyUniformlyOn_univ.mpr hl).differentiableOn
      (Eventually.of_forall fun n => (hd n).differentiableOn) isOpen_univ)
  let G : ℕ → C(ℂ,ℂ) := fun n => ⟨F n,(hd n).continuous⟩
  let g : C(ℂ,ℂ) := ⟨f,hdf.continuous⟩
  have hg : Tendsto G L (𝓝 g) := ContinuousMap.tendsto_of_tendstoLocallyUniformly hl
  obtain ⟨φ,hφ,hconv⟩ := (hg.mapClusterPt.mono hL).tendsto_subseq
  refine ⟨f,hdf,?_,φ,hφ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hconv⟩
  intro z
  simpa only [B,mem_closedBall,dist_zero_right] using hf z (Set.mem_univ _)

#print axioms entire_limit
end Sharpness.Packing
