import BlkTrace

/-! A short initial interval supplies an entry estimate uniform even as its length tends to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


theorem freq_scale (ha : 0 < a) : (freq a)^2 * a^2 = (2*π)^2 := by
  unfold freq
  rw [← mul_pow,div_mul_cancel₀ _ ha.ne']

def margin (D k : ℝ) := (2*π)^2 - k*D^2

theorem margin_pos (hD : 0 < D) (hK : k < (freq D)^2) : 0 < margin D k := by
  unfold margin
  rw [← freq_scale hD]
  exact sub_pos.mpr (mul_lt_mul_of_pos_right hK (by positivity))

theorem Jet.short (p : Jet w f g h) (ha : Pin w f a) (hz : Pin w f z)
    (haz : a < z) (hD : z ≤ a+D) (hk : 0 ≤ k) :
    margin D k * energy g a z ≤ (z-a)^2 * defect g h k a z := by
  have hv := sub_pos.mpr haz
  have ht := mul_le_mul_of_nonneg_left (p.interval ha hz haz) (sq_nonneg (z-a))
  have he : (z-a)^2 * ((freq (z-a))^2 * energy g a z) = (2*π)^2 * energy g a z :=
    by rw [← mul_assoc,mul_comm ((z-a)^2),freq_scale hv]
  rw [he] at ht
  have hl := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hv.le (show z-a ≤ D by linarith) 2)
    (mul_nonneg hk (energy_nonneg g haz.le))
  unfold margin defect
  linarith only [ht,hl]

theorem Jet.entry (p : Jet w f g h) (ha : Pin w f a) (hz : Pin w f z)
    (haz : a < z) (hD : z ≤ a+D) (hk : 0 ≤ k) (hK : k < (freq D)^2) :
    ∃ y ∈ Set.Icc a z, state f g k y ≤ (2*D / margin D k) * defect g h k a z := by
  have hv := sub_pos.mpr haz
  have hl : z-a ≤ D := by linarith
  have hp := margin_pos (hv.trans_le hl) hK
  have hq := hK.le.trans (freq_le hv hl)
  have ht := (mul_le_mul_of_nonneg_right hq (energy_nonneg f haz.le)).trans (p.wire ha hz haz)
  have hc := state_cont p.cf p.cg k
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr haz.le) hc.continuousOn
  have hi := intervalIntegral.integral_mono_on haz.le
    (continuous_const.intervalIntegrable (μ:=volume) a z) (hc.intervalIntegrable _ _)
    (show ∀ x ∈ Set.Icc a z, state f g k y ≤ state f g k x from fun _ h => hm h)
  rw [intervalIntegral.integral_const,smul_eq_mul,state_integral p.cf p.cg] at hi
  have h0 := (energy_nonneg _ haz.le).trans (p.lower ha hz haz hk hq)
  refine ⟨y,hy,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hv
  have h1 := mul_le_mul_of_nonneg_left
    (show (z-a)*state f g k y ≤ 2*energy g a z by linarith only [hi,ht]) hp.le
  have h2 := mul_le_mul_of_nonneg_right hl (mul_nonneg hv.le h0)
  linarith only [h1,h2,p.short ha hz haz hD hk]


#print axioms margin_pos
#print axioms Jet.short
#print axioms Jet.entry
end Sharpness.Packing.Clamp
