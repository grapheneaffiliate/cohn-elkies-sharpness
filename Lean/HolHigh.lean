import HolModulate

/-! Propagation along every direction from one common positive spectral annulus. -/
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

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

variable {e : Space d} {t s₁ : ℝ} {φ : 𝓢(Space d,ℂ)}

variable {D W C : ℝ} {m : Space d → Space d}

variable {h : Space d → ℂ} {v ξ : Space d}

theorem annulus (hh : High h) (hL : 0 < L) :
    ∃ R δ : ℝ, L < R ∧ 0 < δ ∧
      ∀ x : Space d, |‖x‖-R| < δ → 0 < (h x).re := by
  obtain ⟨v,hv,hv'⟩ := hh.support L hL
  have h₁ := hL.trans hv
  let g (t : ℝ) := (h ((t/‖v‖) • v)).re
  have hc : Continuous g := (hh.continuous.comp
    ((continuous_id.div_const ‖v‖).smul continuous_const)).re
  have hg : 0 < g ‖v‖ := by unfold g; rwa [div_self h₁.ne',one_smul]
  obtain ⟨δ,hδ,ht⟩ := Metric.eventually_nhds_iff.mp (hc.continuousAt.eventually
    (lt_mem_nhds hg))
  refine ⟨‖v‖,δ,hv,hδ,fun x hx => ?_⟩
  have he : ‖(‖x‖/‖v‖) • v‖ = ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ h₁.ne']
  rw [← hh.radial he]
  exact ht (show dist ‖x‖ ‖v‖ < δ by rwa [Real.dist_eq])

theorem crossing (he : ‖e‖ = 1) (hR : ‖ξ‖ < R) :
    ∃ a : ℝ, ‖ξ+a • e‖ = R := by
  let g (t : ℝ) := ‖ξ+t • e‖
  have hl : 0 < R := (norm_nonneg _).trans_lt hR
  have hg : Continuous g := by unfold g; fun_prop
  have h₁ : g 0 ≤ R := by simpa [g] using hR.le
  have h₂ : R ≤ g (R+‖ξ‖) := by
    unfold g
    rw [add_comm ξ]
    refine le_trans ?_ (norm_sub_le_norm_add _ _)
    rw [norm_smul,he,mul_one,Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨a,_,ha⟩ := intermediate_value_Icc (by positivity : 0 ≤ R+‖ξ‖) hg.continuousOn
    (Set.mem_Icc.mpr ⟨h₁,h₂⟩)
  exact ⟨a,ha⟩

theorem enter_annulus (hh : High h) (hL : 0 < L) (he : ‖e‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : Space d, ‖ξ‖ ≤ L → ∃ a : ℝ,
      ∀ᶠ t : ℝ in 𝓝 a, ∀ w : Space d, ‖w-(ξ+t • e)‖ ≤ δ → 0 < (h w).re := by
  obtain ⟨R,δ,hR,hδ,h⟩ := annulus hh hL
  refine ⟨δ/2,half_pos hδ,fun ξ hξ => ?_⟩
  obtain ⟨a,ha⟩ := crossing he (hξ.trans_lt hR)
  have hc : Continuous (fun t : ℝ => ‖ξ+t • e‖) := by fun_prop
  have ht := (hc.tendsto a).eventually (ball_mem_nhds _ (half_pos hδ))
  refine ⟨a,?_⟩
  filter_upwards [ht] with t h₁ w hw
  change ‖ξ+t • e‖ ∈ ball ‖ξ+a • e‖ (δ/2) at h₁
  rw [ha,mem_ball,Real.dist_eq] at h₁
  apply h w
  have h₂ := (abs_norm_sub_norm_le w (ξ+t • e)).trans hw
  rw [abs_lt] at h₁ ⊢
  rw [abs_le] at h₂
  constructor <;> linarith

#print axioms enter_annulus
end Boundary
end Sharpness.Packing.Horizon
