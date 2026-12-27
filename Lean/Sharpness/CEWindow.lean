import Sharpness.CECross
import Sharpness.CELimit
import Sharpness.CEBulk

/-!
# From positivity to the Cohn–Elkies bound on every separated set

A negative multiple of volume on the enlarged ball is paired with the
counting measure on the centers. The multiplier is the proposed upper
bound itself. The resulting estimate retains the off-diagonal deficit.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter MeasureTheory Metric
open scoped FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r : ℝ} {f : 𝓢(Space d, ℂ)}

def PositiveEnergy (f : 𝓢(Space d, ℂ)) : Prop :=
  ∀ (s : Finset (Space d)) (B : Set (Space d)), MeasurableSet B → volume B ≠ ⊤ →
    ∀ a : ℝ, 0 ≤ (∑ x ∈ s, ∑ y ∈ s, (f (x-y)).re) -
      2*a*(∑ x ∈ s, ∫ y in B, (f (x-y)).re) +
      a^2 * (∫ x in B, ∫ y in B, (f (x-y)).re)

def cost (f : 𝓢(Space d, ℂ)) := (f 0).re / (𝓕 f 0).re
def vol (d : ℕ) (R : ℝ) := (volume (ball (0 : Space d) R)).toReal

theorem cost_pos (hf : Feasible f r) : 0 < cost f := div_pos hf.first_pos hf.pos

theorem window_estimate (hd : 0 < d) (hf : Feasible f r)
    (he : PositiveEnergy f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset (Space d),
      (∀ x ∈ s, x ∈ ball (0 : Space d) R) →
      (s.card:ℝ) * (f 0).re + defect f s ≤
        (f 0).re * (cost f * (1+ε) * vol d (R+r)) := by
  have hb := bulk d hd r hf (ε*(𝓕 f 0).re) (mul_pos hε hf.pos)
  obtain ⟨T,hT⟩ := eventually_atTop.1 hb
  filter_upwards [eventually_ge_atTop (T-r)] with R hR
  intro s hs
  exact deficit_algebra _ _ _ _ _ _ _ _ hf.first_pos hf.pos
    (he s (ball 0 (R+r)) measurableSet_ball measure_ball_lt_top.ne _)
    (cross_window hf R s hs) (hT (R+r) (by linarith))

theorem comparison_of_energy (hd : 0 < d) (hr : 0 < r)
    (h : ∀ f : 𝓢(Space d, ℂ), Feasible f r → PositiveEnergy f) :
    Comparison d r := by
  rintro S hs _ ⟨f,hf,rfl⟩
  apply window_limit d r hr S (cost f) (cost_pos hf)
  intro ε hε
  filter_upwards [window_estimate hd hf (h f hf) ε hε] with R hR
  intro s hsub
  have hsep : Separated r (s : Set (Space d)) := fun _ hx _ hy hn =>
    hs (hsub hx).1 (hsub hy).1 hn
  have he := hR s (fun _ hx => (hsub hx).2)
  apply (mul_le_mul_iff_right₀ hf.first_pos).mp
  rw [mul_comm (f 0).re]
  exact (le_add_of_nonneg_right (off_diagonal hf hsep)).trans he

#print axioms cost_pos
#print axioms window_estimate
#print axioms comparison_of_energy

end Sharpness.Packing
