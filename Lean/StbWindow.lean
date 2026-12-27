import StbLaw

/-! The boundary error of a translated ball average tends uniformly to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

theorem translated_integral (F : Space d → ℝ) (z : Space d) (R : ℝ) :
    (∫ x in ball (0 : Space d) R, F (z+x)) = ∫ x in ball z R, F x := by
  have h := (measurePreserving_add_left (volume : Measure (Space d)) z).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft z).measurableEmbedding F (ball z R)
  have ht : (fun x => z+x) ⁻¹' ball z R = ball 0 R := by
    ext x
    simp [mem_ball]
  rwa [ht] at h

theorem integral_gap {F : Space d → ℝ} (hc : Continuous F)
    (hb : ∀ x, ‖F x‖ ≤ c) (ha : ‖z‖ ≤ a) (R : ℝ) :
    |(∫ x in ball (0 : Space d) (R+a), F x) - ∫ x in ball z R, F x| ≤
      c * (vol d (R+a) - vol d R) := by
  have hsub : ball z R ⊆ ball (0 : Space d) (R+a) := by
    intro x hx
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x z 0,dist_zero_right z]
  have hi : IntegrableOn F (ball (0 : Space d) (R+a)) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [← setIntegral_sdiff measurableSet_ball hi hsub,← Real.norm_eq_abs]
  have hh := norm_setIntegral_le_of_norm_le_const
    (measure_mono (Set.sdiff_subset (s := ball (0 : Space d) (R+a)) (t := ball z R)) |>.trans_lt
      (measure_ball_lt_top (μ := volume))) (fun x _ => hb x)
  rw [measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
    measureReal_def,measureReal_def,Measure.addHaar_ball_center volume z] at hh
  exact hh

theorem orbit_error (z : Space d) {F : Config d r → ℝ} (hc : Continuous F)
    (hb : ∀ U, ‖F U‖ ≤ c) (hp : 0 < c) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : 0 < R) (U : Config d r),
      |(∫ V, F (shift z V) ∂(law U hR : Measure (Config d r))) -
        ∫ V, F V ∂(law U hR : Measure (Config d r))| < ε := by
  let a := ‖z‖+1
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [volume_padding d a ha (show 0 < 2*c by positivity)
    (show 2*c < 2*c+ε by linarith)] with R h
  intro hR U
  have hv := volume_pos d hR
  let G := fun x => F (shift x U)
  have hg : Continuous G := hc.comp (orbit_continuous U)
  have hb' : ∀ x, ‖G x‖ ≤ c := fun _ => hb _
  have hz := integral_gap hg hb' (show ‖z‖ ≤ a by unfold a; linarith) R
  have h₀ := integral_gap hg hb' (show ‖(0 : Space d)‖ ≤ a by simpa using ha.le) R
  rw [law_integral U hR (show Continuous (fun V => F (shift z V)) from hc.comp (shift_continuous z)),law_integral U hR hc]
  simp only [shift_add]
  change |(∫ x in ball (0 : Space d) R, G (z+x)) / vol d R -
    (∫ x in ball (0 : Space d) R, G x) / vol d R| < ε
  rw [translated_integral,← sub_div,abs_div,abs_of_pos hv,div_lt_iff₀ hv]
  apply abs_lt.mpr
  constructor <;> linarith only [h,(abs_le.mp hz).1,(abs_le.mp hz).2,
    (abs_le.mp h₀).1,(abs_le.mp h₀).2]

#print axioms translated_integral
#print axioms integral_gap
#print axioms orbit_error
end Sharpness.Packing.Stability
