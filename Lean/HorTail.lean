import HorBackground

/-! Translation-uniform background removal in the interior. -/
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

variable {φ : 𝓢(Space d,ℂ)}
open scoped ComplexConjugate

open HalfMass
variable {g : 𝓢(Space d,ℂ)} {G : Growing d r f}

theorem ft_total (φ : 𝓢(Space d,ℂ)) : (∫ x, ft φ x) = φ 0 := by
  rw [integral_at_zero]
  have h : 𝓕⁻ (ft φ) = φ := FourierPair.fourierInv_fourier_eq φ
  have h' := congrArg (fun g : 𝓢(Space d,ℂ) => g 0) h
  change (𝓕⁻ (ft φ)) 0 = φ 0 at h'
  rwa [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,neg_zero,
    ← SchwartzMap.fourier_coe] at h'

theorem tail_ball (φ : 𝓢(Space d,ℂ)) (he : 0 < ε) :
    ∃ M : ℝ, ∀ R : ℝ, ∀ y : Space d, M + dist y 0 < R →
      dist (∫ x in ball (0:Space d) R, ft φ (x-y)) (φ 0) ≤ ε := by
  obtain ⟨g,hg,h₁,_,hi⟩ :=
    ((ft φ).integrable (μ:=volume)).exists_hasCompactSupport_integral_sub_le he
  obtain ⟨M,hM⟩ := hg.isCompact.isBounded.subset_closedBall (0:Space d)
  refine ⟨M,fun R y hy => ?_⟩
  have ht := ((ft φ).integrable (μ:=volume)).comp_sub_right y
  rw [← ft_total φ,← integral_sub_right_eq_self (ft φ) y,
    ← integral_add_compl measurableSet_ball ht,dist_self_add_right]
  let B := ball (0:Space d) R
  let e (x : Space d) := ‖ft φ x-g x‖
  have hi' : Integrable e := ((ft φ).integrable.sub hi).norm
  have hb : (∫ x in Bᶜ, ‖ft φ (x-y)‖) ≤ ∫ x, e (x-y) := by
    refine le_trans ?_ (setIntegral_le_integral (s:=Bᶜ) (hi'.comp_sub_right y)
      (Eventually.of_forall (fun _ => norm_nonneg _)))
    apply setIntegral_mono_on ht.norm.integrableOn (hi'.comp_sub_right y).integrableOn
      measurableSet_ball.compl
    intro x hx
    have hz : g (x-y) = 0 := by
      by_contra hn
      have hh := mem_closedBall.mp (hM (subset_closure (s:=Function.support g) hn))
      rw [dist_zero_right,← dist_eq_norm] at hh
      exact hx (mem_ball.mpr (by linarith [dist_triangle x y 0]))
    simp [e,hz]
  rw [integral_sub_right_eq_self] at hb
  exact (norm_integral_le_integral_norm _).trans (hb.trans h₁)

theorem Growing.tail (G : Growing d r f) (hr : 0 < r) (φ : 𝓢(Space d,ℂ)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ ball (0:Space d) (G.R n/2),
      dist (∫ x in ball (0:Space d) (G.padded n), ft φ (x-y)) (φ 0) ≤ ε := by
  obtain ⟨M,hM⟩ := tail_ball φ he
  filter_upwards [G.large.eventually (eventually_ge_atTop (2*M))] with n hn y hy
  exact hM _ _ (by unfold padded; linarith [mem_ball.mp hy])

#print axioms Growing.tail
end Sharpness.Packing.Horizon
