import BlkModes

/-! Periodic Wirtinger on a real interval using Parseval with the exact normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G : ℝ → ℝ}

def energy (f : ℝ → ℝ) (a b : ℝ) := ∫ x in a..b, (f x)^2

theorem energy_nonneg (f : ℝ → ℝ) (hab : a ≤ b) : 0 ≤ energy f a b :=
  intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _

theorem energy_add (hf : Continuous f) (a b c : ℝ) :
    energy f a b + energy f b c = energy f a c :=
  intervalIntegral.integral_add_adjacent_intervals ((hf.pow 2).intervalIntegrable _ _)
    ((hf.pow 2).intervalIntegrable _ _)

theorem energy_mono (hf : Continuous f) (hab : a ≤ b) (hxy : x ≤ y) :
    energy f b x ≤ energy f a y := by
  linarith only [energy_add hf a b x,energy_add hf a x y,energy_nonneg f hab,energy_nonneg f hxy]

theorem energy_sum (hab : a < b) (hf : Continuous f) :
    HasSum (fun n : ℤ => ‖AddCircle.fourierCoeffOn hab (fun x => (f x : ℂ)) n‖^2)
      ((b-a)⁻¹ * energy f a b) := by
  have hc := Complex.continuous_ofReal.comp hf
  have hm : MemLp (fun x => (f x:ℂ)) 2 (volume.restrict (Set.Ioc a b)) :=
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
      ((hc.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  simpa only [smul_eq_mul,energy,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    AddCircle.hasSum_sq_fourierCoeffOn hab hm

theorem wirtinger (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) (hab : a < b)
    (he : f b = f a) (hz : (∫ x in a..b, f x) = 0) :
    (freq (b-a))^2 * energy f a b ≤ energy g a b := by
  have hh (n : ℤ) := coeff_ineq (f:=fun x => (f x:ℂ)) (g:=fun x => (g x:ℂ))
    (Complex.continuous_ofReal.comp hf) (Complex.continuous_ofReal.comp hg)
    (fun x => (hd x).ofReal_comp) hab (by rw [he])
    (by rw [intervalIntegral.integral_ofReal,hz,Complex.ofReal_zero]) n
  have h₁ := (energy_sum hab hf).mul_left ((freq (b-a))^2)
  have h₂ := energy_sum hab hg
  have hp := freq_pos (sub_pos.mpr hab)
  have hw := h₁.summable.tsum_le_tsum (fun n => by
    rw [← mul_pow];exact pow_le_pow_left₀ (by positivity) (hh n) 2) h₂.summable
  rw [h₁.tsum_eq,h₂.tsum_eq,mul_left_comm] at hw
  exact le_of_mul_le_mul_left hw (inv_pos.mpr (sub_pos.mpr hab))

#print axioms energy_sum
#print axioms wirtinger
end Sharpness.Packing.Clamp
