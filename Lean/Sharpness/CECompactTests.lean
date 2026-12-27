import Sharpness.CEEntireLimit
import Sharpness.CETightLimit
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Compact convergence of uniformly bounded equicontinuous sequences
and passage through the Fourier integral. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Metric Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap Real RealInnerProductSpace
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {u : ℕ → Space d → ℂ} {v : Space d → ℂ}

theorem equi_limit (he : Equicontinuous u) (hb : ∀ n x, ‖u n x‖ ≤ 2) :
    ∃ f : Space d → ℂ, Continuous f ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ TendstoLocallyUniformly (u ∘ φ) f atTop := by
  let B := fun _ : Space d => closedBall (0 : ℂ) 2
  have hc : IsCompact (Set.univ.pi B) := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hm : ∀ᶠ n in atTop, u n ∈ Set.univ.pi B := by
    refine Eventually.of_forall fun n x _ => ?_
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hb n x)
  obtain ⟨f,_,hcl⟩ := hc.exists_mapClusterPt_of_frequently hm.frequently
  obtain ⟨L,hL,ht⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hp := tendsto_pi_nhds.mp ht
  have hu : TendstoLocallyUniformly u f L := by
    apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε x
    have h₁ := Metric.equicontinuousAt_iff_right.mp (he x) (ε/4) (by positivity)
    refine ⟨_,h₁,?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (hp x) (ε/4) (by positivity)] with n hn
    intro y hy
    change ∀ i, dist (u i x) (u i y) < ε/4 at hy
    have hlim : dist (f x) (f y) ≤ ε/4 :=
      le_of_tendsto ((hp x).dist (hp y)) (Eventually.of_forall fun i => (hy i).le)
    rw [dist_comm] at hn
    rw [dist_comm] at hlim
    linarith only [hn,hlim,hy n,hε,dist_triangle (f y) (f x) (u n y),
      dist_triangle (f x) (u n x) (u n y)]
  have hf := hu.continuous (Eventually.of_forall he.continuous).frequently
  let G : ℕ → C(Space d,ℂ) := fun n => ⟨u n,he.continuous n⟩
  let g : C(Space d,ℂ) := ⟨f,hf⟩
  have hg : Tendsto G L (𝓝 g) := ContinuousMap.tendsto_of_tendstoLocallyUniformly hu
  obtain ⟨φ,hφ,hconv⟩ := (hg.mapClusterPt.mono hL).tendsto_subseq
  exact ⟨f,hf,φ,hφ,ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hconv⟩

theorem tight_fourier (hi : ∀ n, Integrable (u n)) (hc : ∀ n, Continuous (u n))
    (hv : Continuous v) (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hb : ∀ n x, ‖u n x‖ ≤ 2) (hm : MassTight u) (w : Space d) :
    Tendsto (fun n => 𝓕 (u n) w) atTop (𝓝 (𝓕 v w)) := by
  let p (x : Space d) := Complex.exp ((-2*π*⟪x,w⟫ : ℝ) * Complex.I)
  have hp : Continuous p := by unfold p; fun_prop
  have hn (x : Space d) (z : ℂ) : ‖p x • z‖ = ‖z‖ := by
    simp [p,Complex.norm_exp]
  have h' := tight_limit (u:=fun n x => p x • u n x) (v:=fun x => p x • v x)
  simp only [Real.fourier_eq']
  refine (h' ?_ (fun n => hp.smul (hc n)) (hp.smul hv)
    (fun x => tendsto_const_nhds.smul (ht x)) ?_ ?_).2
  · intro n
    apply (hi n).norm.mono' (hp.smul (hc n)).aestronglyMeasurable
    exact .of_forall fun x => (hn x _).le
  · intro n x
    rw [hn]
    exact hb n x
  · unfold MassTight
    simp_rw [hn]
    exact hm

#print axioms equi_limit
#print axioms tight_fourier
end Sharpness.Packing
