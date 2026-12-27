import Sharpness.DiskMass
import Sharpness.Rays
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multiplicity counts for entire functions

Use the actual divisor on a closed disk. A real zero in [x-r,x+r]
contributes its full order, including at either endpoint. The index
zero is excluded even when the interval starts at zero.
-/

set_option autoImplicit false
open Function MeromorphicOn Metric Real Set

namespace Sharpness

noncomputable def mass (F : ℂ → ℂ) (c : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  (divisor F (closedBall c |r|) z : ℝ)

noncomputable def positiveCount (F : ℂ → ℂ) (x r : ℝ) : ℝ :=
  ∑ᶠ z : ℂ, if z.im = 0 ∧ 0 < z.re then mass F x r z else 0

/-- The lower uniform density of positive real zeros, counted with
multiplicity, is at least δ. The interval starts at x-r ≥ 0, and the
length threshold is independent of x. -/
def LowerDensity (F : ℂ → ℂ) (δ : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < δ → ∃ L : ℝ, 0 < L ∧
    ∀ x r : ℝ, L ≤ r → r ≤ x → 2 * a * r ≤ positiveCount F x r

theorem analytic_on {F : ℂ → ℂ} (hf : Differentiable ℂ F) (s : Set ℂ) :
    AnalyticOnNhd ℂ F s := fun z _ => hf.analyticAt z

theorem mass_finite (F : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    HasFiniteSupport (mass F c r) := by
  refine ((divisor F (closedBall c |r|)).finiteSupport (isCompact_closedBall ..)).subset ?_
  intro z hz
  simpa only [mem_support, mass, ne_eq, Int.cast_eq_zero] using hz

theorem mass_nonneg {F : ℂ → ℂ} (hf : Differentiable ℂ F) (c : ℂ) (r : ℝ) (z : ℂ) :
    0 ≤ mass F c r z := by
  have h : (0 : ℤ) ≤ divisor F (closedBall c |r|) z :=
    (analytic_on hf _).divisor_nonneg z
  unfold mass
  exact_mod_cast h

theorem mass_mem {F : ℂ → ℂ} {c z : ℂ} {r : ℝ} (hz : mass F c r z ≠ 0) :
    z ∈ closedBall c |r| := by
  by_contra h
  apply hz
  simp [mass, h]

theorem mass_same {F : ℂ → ℂ} (hf : Differentiable ℂ F) {c c' z : ℂ} {r t : ℝ}
    (hz : z ∈ closedBall c |r|) (hz' : z ∈ closedBall c' |t|) :
    mass F c r z = mass F c' t z := by
  unfold mass
  rw [(analytic_on hf _).divisor_apply hz, (analytic_on hf _).divisor_apply hz']

theorem mass_at_center {F : ℂ → ℂ} (hf : Differentiable ℂ F) {c : ℂ}
    (hc : F c ≠ 0) (r : ℝ) : mass F c r c = 0 := by
  have h : c ∈ closedBall c |r| := by simp
  rw [mass, (analytic_on hf _).divisor_apply h, (hf.analyticAt c).analyticOrderAt_eq_zero.mpr hc]
  simp

theorem mass_disk {F : ℂ → ℂ} (hf : Differentiable ℂ F) {c : ℂ} (hc : F c ≠ 0) :
    DiskMass (fun z => ‖c - z‖) (mass F c) where
  finite := mass_finite F c
  nonneg := mass_nonneg hf c
  near r z hr hz := by
    have hzc : c ≠ z := by
      rintro rfl
      exact hz (mass_at_center hf hc r)
    exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hzc),
      by simpa only [mem_closedBall, dist_eq_norm', abs_of_pos hr] using mass_mem hz⟩
  nested r t z hr hrt hz := by
    have h := mass_mem hz
    exact mass_same hf h (closedBall_subset_closedBall
      (by rwa [abs_of_pos hr, abs_of_pos (hr.trans_le hrt)]) h)

theorem positiveCount_le {F : ℂ → ℂ} (hf : Differentiable ℂ F) (x r : ℝ) :
    positiveCount F x r ≤ ∑ᶠ z, mass F x r z := by
  refine finsum_le_finsum ?_ (mass_finite _ _ _) ?_
  · refine (mass_finite F x r).subset ?_
    intro z hz
    simp only [mem_support, ne_eq] at hz ⊢
    intro h
    apply hz
    simp [h]
  intro z
  dsimp only
  split
  · exact le_rfl
  · exact mass_nonneg hf _ _ _

theorem mass_tilt {F : ℂ → ℂ} (hf : Differentiable ℂ F) (k : ℝ) (c : ℂ) (r : ℝ) :
    mass (tilt F k) c r = mass F c r := by
  let G := fun z : ℂ => Complex.exp (k * z)
  have hg : Differentiable ℂ G := by unfold G; fun_prop
  have hfg : Differentiable ℂ (tilt F k) := hf.mul hg
  funext z
  by_cases h : z ∈ closedBall c |r|
  · have ho : analyticOrderAt (tilt F k) z = analyticOrderAt F z := by
      change analyticOrderAt (fun w => F w * G w) z = _
      rw [analyticOrderAt_fun_mul (hf.analyticAt z) (hg.analyticAt z),
        (hg.analyticAt z).analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _), add_zero]
    unfold mass
    rw [(analytic_on hfg _).divisor_apply h, (analytic_on hf _).divisor_apply h, ho]
  · simp [mass, h]

theorem LowerDensity.total_tilt {F : ℂ → ℂ} {δ : ℝ} (h : LowerDensity F δ)
    (hf : Differentiable ℂ F) (k : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x r : ℝ, L ≤ r → r ≤ x →
      2 * a * r ≤ ∑ᶠ z, mass (tilt F k) x r z := by
  obtain ⟨L, hL, hl⟩ := h a ha ha'
  refine ⟨L, hL, ?_⟩
  intro x r hr hx
  rw [mass_tilt hf]
  exact (hl _ _ hr hx).trans (positiveCount_le hf x r)

end Sharpness

#print axioms Sharpness.mass_disk
#print axioms Sharpness.positiveCount_le
#print axioms Sharpness.mass_tilt
#print axioms Sharpness.LowerDensity.total_tilt
