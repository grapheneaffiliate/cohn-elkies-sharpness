import Sharpness.CEAbundant
import Sharpness.CEGrowth
import Sharpness.CEZeroBound

/-! A nonzero entire function of exponential type cannot vanish at the
persistent lengths forced by equality. This uses no optimizer hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Metric Filter MeasureTheory
open scoped Topology FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ} {F : ℂ → ℂ}

theorem persistent_exponential (hd : 2 ≤ d) (hr : 0 < r)
    (hl : LP d r = 1) (he : density d r = 1)
    (hF : Differentiable ℂ F) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hg : ∀ z, ‖F z‖ ≤ C * Real.exp (D * ‖z‖))
    (hz : ∀ v : Space d, r ≤ ‖v‖ → Persistent r v → F (‖v‖ : ℂ) = 0) :
    F 0 = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨n,hn',ha⟩ := cubic_growth hp hC (by positivity : 0 < D * (3 * (13*r)))
  obtain ⟨s,hs,ht⟩ := persistent_cubic hd hr hl he n
  let R := 13*r*(n:ℝ)^2
  have hR : 0 < R := by unfold R; positivity
  have hb (z : ℂ) (h : ‖z‖ = 3*R) :
      ‖F z‖ ≤ C * Real.exp (D * (3 * (13*r)) * (n:ℝ)^2) := by
    apply (hg z).trans_eq
    rw [h]
    unfold R
    ring_nf
  apply ha.not_ge
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs)
    hp.le).trans (zero_bound hF hR hb s ?_)
  intro a ha
  obtain ⟨hb,hc,v,rfl,hv⟩ := ht a ha
  exact ⟨hr.trans_le hc,hb,hz v hc hv⟩

theorem spectral_mass {f : 𝓢(Space d, ℂ)} (hf : Feasible f r) :
    (∫ x, ‖𝓕 f x‖) = (f 0).re := by
  have hn (x) : ‖𝓕 f x‖ = (𝓕 f x).re := by
    have h : ((𝓕 f x).re:ℂ) = 𝓕 f x := Complex.ext rfl (hf.realHat x).symm
    exact (congrArg norm h.symm).trans (by rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hf.nonneg x)])
  simp_rw [hn]
  have h : (∫ x, (𝓕 f x).re) = (∫ x, 𝓕 f x).re := integral_re (𝓕 f).integrable
  rw [h,integral_at_zero,fourier_square hf.radial]

variable {ι : Type} {l : Filter ι} [l.NeBot]
variable {f : ι → 𝓢(Space d, ℂ)} {G : ι → ℂ → ℂ} {ε : ι → ℝ}

theorem persistent_limit (hf : ∀ i, Feasible (f i) r)
    (hn : ∀ i, (𝓕 (f i) 0).re = 1)
    (hc : ∀ i, (f i 0).re < 1 + ε i) (ht : Tendsto ε l (𝓝 0))
    (hg : ∀ i, ∀ x : Space d, dist (G i (‖x‖ : ℂ)) (f i x) ≤ ε i)
    (hF : Continuous F) (hu : TendstoLocallyUniformly G F l)
    (x : Space d) (hp : Persistent r x) : F (‖x‖ : ℂ) = 0 := by
  by_contra h
  let b := ‖F (‖x‖ : ℂ)‖ / 4
  have hb : 0 < b := div_pos (norm_pos_iff.mpr h) (by norm_num)
  obtain ⟨t,ht',hall⟩ := Metric.tendstoLocallyUniformly_iff.mp hu b hb (‖x‖:ℂ)
  have hnorm : Continuous (fun y : Space d => (‖y‖:ℂ)) := by fun_prop
  have hv : ∀ᶠ y : Space d in 𝓝 x, 3*b < ‖F (‖y‖:ℂ)‖ :=
    ((hF.comp hnorm).norm.continuousAt (x:=x)).eventually
      (lt_mem_nhds (show 3*b < ‖F (‖x‖ : ℂ)‖ by unfold b at *;linarith))
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hnorm.continuousAt (x:=x) ht') hv)
  apply hp U ho hx
  refine ⟨b,hb,?_⟩
  intro δ hδ
  obtain ⟨i,hi,h₁,h₂⟩ := (hall.and ((ht.eventually (gt_mem_nhds hb)).and
    (ht.eventually (gt_mem_nhds hδ)))).exists
  refine ⟨f i,hf i,hn i,(hc i).trans (by linarith),?_⟩
  intro y hy hy'
  have h₃ := (hU hy).2
  have h₄ := hi _ (hU hy).1
  have h₅ := dist_triangle (F (‖y‖:ℂ)) (G i (‖y‖:ℂ)) (f i y)
  have h₆ := dist_triangle (F (‖y‖:ℂ)) (f i y) 0
  rw [dist_zero_right,dist_zero_right] at h₆
  have hreal : ((f i y).re:ℂ) = f i y := Complex.ext rfl ((hf i).real y).symm
  have hneg : ‖f i y‖ = -(f i y).re :=
    (congrArg norm hreal.symm).trans (by rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos ((hf i).tail y hy')])
  change 3*b < ‖F (‖y‖:ℂ)‖ at h₃
  linarith only [h₃,h₄,h₅,h₆,hneg,h₁,hg i y]

#print axioms persistent_exponential
#print axioms spectral_mass
#print axioms persistent_limit
end Sharpness.Packing
