import Sharpness.Twist
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential bounds in both closed sectors

Map the two sectors to horizontal strips by the logarithm. A strip
of width θ < π admits growth exponent one. The signs of the twists
are opposite in the two strips.
-/

set_option autoImplicit false
open Real

namespace Sharpness

theorem differentiable_tilt {F : ℂ → ℂ} (hf : Differentiable ℂ F) (k : ℝ) :
    Differentiable ℂ (tilt F k) := by
  unfold tilt
  fun_prop

theorem strip_of_growth {f : ℂ → ℂ} {u v B a M : ℝ} (hd : Differentiable ℂ f)
    (hg : ∀ z, ‖f z‖ ≤ M * Real.exp (a * Real.exp |z.re|))
    (huv : u < v) (hwidth : v - u < π)
    (hu : ∀ w : ℂ, w.im = u → ‖f w‖ ≤ B)
    (hv : ∀ w : ℂ, w.im = v → ‖f w‖ ≤ B)
    {w : ℂ} (hu' : u ≤ w.im) (hv' : w.im ≤ v) : ‖f w‖ ≤ B := by
  refine PhragmenLindelof.horizontal_strip (f := f) (a := u) (b := v)
    hd.diffContOnCl ?_ hu hv hu' hv'
  refine ⟨1, (one_lt_div (sub_pos.mpr huv)).mpr hwidth, a,
    Asymptotics.isBigO_iff.mpr ⟨M, Filter.Eventually.of_forall ?_⟩⟩
  intro z
  simp only [Real.norm_eq_abs, Real.abs_exp, one_mul]
  exact hg z

theorem twist_differentiable {F : ℂ → ℂ} (hf : Differentiable ℂ F) (b : ℝ) :
    Differentiable ℂ (twist F b) := by
  unfold twist
  fun_prop

theorem twist_strip {F : ℂ → ℂ} {k m M B b u v : ℝ} (hf : Differentiable ℂ F)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hg : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (m * (‖z‖ - z.re)))
    (huv : u < v) (hwidth : v - u < π)
    (hu : ∀ w : ℂ, w.im = u → ‖twist (tilt F k) b (Complex.exp w)‖ ≤ B)
    (hv : ∀ w : ℂ, w.im = v → ‖twist (tilt F k) b (Complex.exp w)‖ ≤ B)
    {w : ℂ} (hu' : u ≤ w.im) (hv' : w.im ≤ v) :
    ‖twist (tilt F k) b (Complex.exp w)‖ ≤ B := by
  have ht := twist_differentiable (differentiable_tilt hf k) b
  exact strip_of_growth (f := fun z => twist (tilt F k) b (Complex.exp z))
    (ht.comp Complex.differentiable_exp) (twist_growth hm hM hg) huv hwidth hu hv hu' hv'

theorem two_sectors {F : ℂ → ℂ} {k m M b θ : ℝ} (hf : Differentiable ℂ F)
    (hθ : 0 < θ) (hπ : θ < π) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hM : 1 ≤ M) (hg : ∀ z : ℂ, ‖F z‖ ≤ M * Real.exp (m * (‖z‖ - z.re)))
    (ray : Decays F k) (hangle : k * cos θ + m * (1 - cos θ) ≤ b * sin θ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z : ℂ, |z.arg| ≤ θ →
      ‖tilt F k z‖ ≤ B * Real.exp (b * |z.im|) := by
  obtain ⟨D, hD, hd⟩ := ray
  let B := max D M
  have hDB : D ≤ B := le_max_left _ _
  have hMB : M ≤ B := le_max_right _ _
  have hB : 1 ≤ B := hD.trans hDB
  have hM' : 0 ≤ M := zero_le_one.trans hM
  have hzero (c : ℝ) (w : ℂ) (hw : w.im = 0) :
      ‖twist (tilt F k) c (Complex.exp w)‖ ≤ B := (twist_on_axis hd c w hw).trans hDB
  refine ⟨B, hB, ?_⟩
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz'
  · simpa using (tilt_norm_real.mpr (hd 0 le_rfl)).trans hDB
  rw [abs_le] at hz
  rcases le_total 0 z.arg with h | h
  · apply untwist (zero_le_one.trans hB) hb (Or.inl rfl) hz'
    apply twist_strip hf hm hM' hg hθ (by simpa using hπ) (hzero b) _ (by rwa [Complex.log_im])
      (by rw [Complex.log_im]; exact hz.2)
    intro w hw
    apply le_trans _ hMB
    exact twist_at_boundary hg hM' (by rw [hw]; exact hangle)
  · apply untwist (zero_le_one.trans hB) hb (Or.inr rfl) hz'
    apply twist_strip hf hm hM' hg (neg_lt_zero.mpr hθ) (by simpa using hπ) _ (hzero (-b))
      (by rw [Complex.log_im]; exact hz.1) (by rwa [Complex.log_im])
    intro w hw
    apply le_trans _ hMB
    exact twist_at_boundary hg hM' (by rw [hw, cos_neg, sin_neg, neg_mul_neg]; exact hangle)

end Sharpness

#print axioms Sharpness.differentiable_tilt
#print axioms Sharpness.twist_strip
#print axioms Sharpness.two_sectors
