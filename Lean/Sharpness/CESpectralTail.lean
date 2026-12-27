import Sharpness.CESpectralLimit
import Sharpness.CEEntireLimit
import Sharpness.CEEntire

/-! No fixed spectral cutoff approximates normalized equality. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Metric Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap Real
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r B : ℝ}

def highMass (f : 𝓢(Space d, ℂ)) (B : ℝ) :=
  ∫ x in (closedBall (0:Space d) B)ᶜ, ‖𝓕 f x‖

theorem approx_line (hd : 0 < d) {f : 𝓢(Space d, ℂ)} (hf : Feasible f r)
    (hc : (f 0).re ≤ 2) (hB : 0 < B) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ x : Space d, dist (G (‖x‖:ℂ)) (f x) ≤ highMass f B) ∧
      ∀ z, ‖G z‖ ≤ 2 * Real.exp (2*π*B * ‖z‖) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ ⟨0,hd⟩
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨G,hG,hg,hm⟩ := entire_line_tail (𝓕 f) e he hB
  rw [fourier_square hf.radial] at hg
  refine ⟨G,hG,?_,fun z => (hm z).trans ?_⟩
  · intro x
    have hr : f (‖x‖ • e) = f x := hf.radial (by simp [norm_smul,he])
    have h := hg ‖x‖
    rw [hr] at h
    rw [dist_eq_norm]
    exact h
  · rw [spectral_mass hf]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

theorem spectral_tail (hd : 2 ≤ d) (hr : 0 < r)
    (hl : LP d r = 1) (he : density d r = 1) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : 𝓢(Space d, ℂ), Feasible f r →
      (𝓕 f 0).re = 1 → (f 0).re < 1+δ → δ ≤ highMass f B := by
  by_contra! bad
  let ε (n : ℕ) := 1 / ((n:ℝ)+1)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf hn hc hm using fun n => bad (ε n) (by unfold ε; positivity)
  have hh (n : ℕ) : (f n 0).re ≤ 2 := by
    have hu : ε n ≤ 1 := div_le_self zero_le_one (by simp)
    linarith [hc n]
  choose G hG ha hb using fun n => approx_line (by omega) (hf n) (hh n) hB
  obtain ⟨F,hF,hu,φ,hφ,hlim⟩ := entire_limit G hG hb
  have hε := ht.comp hφ.tendsto_atTop
  have hz := persistent_exponential hd hr hl he hF (by norm_num) (by positivity) hu
    (fun x _ hp => persistent_limit (f:=f ∘ φ) (fun i => hf (φ i)) (fun i => hn (φ i))
      (fun i => hc (φ i)) hε (fun i y => (ha (φ i) y).trans (hm (φ i)).le)
      hF.continuous hlim x hp)
  obtain ⟨t,ht',hall⟩ := Metric.tendstoLocallyUniformly_iff.mp hlim (1/2) (by norm_num) 0
  obtain ⟨i,hi,hsmall⟩ := (hall.and (hε.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2)))).exists
  have h₀ := hi 0 (mem_of_mem_nhds ht')
  rw [hz,Function.comp_apply,dist_zero_left] at h₀
  have h₁ := (ha (φ i) 0).trans_lt (hm (φ i))
  rw [norm_zero,Complex.ofReal_zero,dist_comm] at h₁
  have h₂ := dist_triangle (f (φ i) 0) (G (φ i) 0) 0
  rw [dist_zero_right,dist_zero_right] at h₂
  have h₃ : LP d r ≤ cost (f (φ i)) :=
    csInf_le (ratios_bdd _ _) ⟨f (φ i),hf (φ i),rfl⟩
  rw [hl,cost,hn,div_one] at h₃
  change ε (φ i) < 1/2 at hsmall
  linarith only [h₀,h₁,h₂,h₃,hsmall,Complex.re_le_norm (f (φ i) 0)]

theorem normalized_near (hr : 0 < r) (hl : LP d r = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ f : 𝓢(Space d, ℂ), Feasible f r ∧ (𝓕 f 0).re = 1 ∧ (f 0).re < 1+η := by
  obtain ⟨f,hf,hcost⟩ := near_test d hr hη
  obtain ⟨g,hg,hu,hv⟩ := normalize_test hf
  rw [hl,mul_one,cost,div_eq_inv_mul] at hcost
  exact ⟨g,hg,hu,(hv 0).trans_lt hcost⟩

theorem spectral_positive (hd : 2 ≤ d) (hr : 0 < r) (hl : LP d r = 1)
    (he : density d r = 1) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η →
      ∃ f : 𝓢(Space d, ℂ), Feasible f r ∧ (𝓕 f 0).re = 1 ∧ (f 0).re < 1+η ∧
        δ ≤ highMass f B ∧ ∃ x : Space d, B < ‖x‖ ∧ 0 < (𝓕 f x).re := by
  obtain ⟨δ,hδ,h⟩ := spectral_tail hd hr hl he hB
  refine ⟨δ,hδ,?_⟩
  intro η hη
  obtain ⟨f,hf,hn,hc⟩ := normalized_near hr hl (lt_min hη hδ)
  have hm := h f hf hn (hc.trans_le (by gcongr; exact min_le_right η δ))
  refine ⟨f,hf,hn,hc.trans_le (by gcongr; exact min_le_left η δ),hm,?_⟩
  by_contra! hno
  have hz : highMass f B = 0 := by
    unfold highMass
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hx' : B < ‖x‖ := by simpa [mem_closedBall] using hx
    have hx0 : 𝓕 f x = 0 := Complex.ext
      (le_antisymm (hno x hx') (hf.nonneg x)) (hf.realHat x)
    rw [hx0,norm_zero]
  exact hδ.not_ge (hm.trans_eq hz)

#print axioms normalized_near
#print axioms spectral_positive
#print axioms approx_line
#print axioms spectral_tail
end Sharpness.Packing
