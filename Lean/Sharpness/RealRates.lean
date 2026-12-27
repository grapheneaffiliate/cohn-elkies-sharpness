import Sharpness.Sector
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Two real-variable steps for the local Jensen argument

A finite sequence of concentric disks suffices for the logarithmic
counting estimate. The parameter choice for the sector argument
works on the full open upper semicircle.
-/

set_option autoImplicit false
open Real

namespace Sharpness

/-- Each step is no longer than (a-b)L/b. The elementary logarithm
bound then retains slope 2b from the count 2a r. -/
theorem log_step {a b L r t : ℝ} (hL : 0 < L) (hb : 0 < b)
    (hba : b < a) (hLr : L ≤ r) (hrt : r ≤ t) (ht : t ≤ r + (a - b) * L / b) :
    2 * b * (t - r) ≤ 2 * a * r * Real.log (t / r) := by
  have hr := hL.trans_le hLr
  have ht' := hr.trans_le hrt
  have ha := hb.trans hba
  have h1 : b * t ≤ a * r := by
    have h2 : (t - r) * b ≤ (a - b) * L :=
      (le_div_iff₀ hb).mp (by linarith only [ht])
    linarith only [h2, mul_le_mul_of_nonneg_left hLr (sub_nonneg.mpr hba.le)]
  have hlog : (t - r) / t ≤ Real.log (t / r) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hr ht')
    rw [Real.log_div hr.ne' ht'.ne'] at h
    rw [Real.log_div ht'.ne' hr.ne', sub_div, div_self ht'.ne']
    linarith
  calc
    2 * b * (t - r) = (2 * (b * t)) * ((t - r) / t) := by field_simp
    _ ≤ (2 * (a * r)) * ((t - r) / t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (div_nonneg (sub_nonneg.mpr hrt) ht'.le)
    _ ≤ 2 * a * r * Real.log (t / r) := by
      rw [mul_assoc (2 : ℝ) a r]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Integrated Jensen gain. No derivative of the counting function and
no hypothesis on zeros below radius L are required. -/
theorem log_steps {a b L R : ℝ} (hL : 0 < L) (hb : 0 < b)
    (hba : b < a) (hLR : L ≤ R) {g : ℝ → ℝ}
    (hstep : ∀ r t, L ≤ r → r ≤ t → t ≤ R →
      g r + 2 * a * r * Real.log (t / r) ≤ g t) :
    g L + 2 * b * (R - L) ≤ g R := by
  let Δ := (a - b) * L / b
  have hΔ : 0 < Δ := div_pos (mul_pos (sub_pos.mpr hba) hL) hb
  let r := fun n : ℕ => min R (L + n * Δ)
  have hLL (n : ℕ) : L ≤ r n := le_min hLR (le_add_of_nonneg_right (by positivity))
  have steps (n : ℕ) : g L + 2 * b * (r n - L) ≤ g (r n) := by
    induction n with
    | zero => simp [r, min_eq_right hLR]
    | succ n ih =>
      have hr : r n ≤ r (n + 1) := by
        apply min_le_min le_rfl
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith
      have hn : r (n + 1) ≤ r n + Δ := by
        dsimp [r]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
            ← min_add_add_right]
        exact min_le_min (le_add_of_nonneg_right hΔ.le) le_rfl
      have gain := log_step hL hb hba (hLL n) hr hn
      have row := hstep (r n) (r (n + 1)) (hLL n) hr (min_le_left _ _)
      linarith only [row, gain, ih]
  obtain ⟨n, hn⟩ := exists_nat_ge ((R - L) / Δ)
  have final : r n = R :=
    min_eq_left (by linarith only [(div_le_iff₀ hΔ).mp hn])
  simpa only [final] using steps n

/-- If every sector estimate would improve the optimal decay rate,
the corresponding angular bound must hold even at an obtuse angle. -/
theorem angular_limit {K C d θ ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ)
    (hθ : 0 < θ) (hπ : θ < π)
    (test : ∀ k m b γ : ℝ, k < K → C < m → 0 < b → b / π < γ → γ < d →
      k * cos θ + m * (1 - cos θ) ≤ b * sin θ →
      k + 2 * (γ - b / π) * ρ ≤ K) :
    π * d * sin θ ≤ K * cos θ + C * (1 - cos θ) := by
  have hp := Real.pi_pos
  have hs := sin_pos_of_pos_of_lt_pi hθ hπ
  by_contra! fail
  let v := K * cos θ + C * (1 - cos θ)
  have h1 : max 0 (v / sin θ) < π * d :=
    max_lt (by positivity) ((div_lt_iff₀ hs).mpr fail)
  obtain ⟨b, low, high⟩ := exists_between h1
  have hb : 0 < b := (le_max_left _ _).trans_lt low
  have h2 : b / π < d := (div_lt_iff₀ hp).mpr (by linarith only [high])
  obtain ⟨γ, hγ, hγ'⟩ := exists_between h2
  have h3 : v < b * sin θ := (div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt low)
  obtain ⟨ε, hε, hsmall⟩ := exists_between (lt_min
    (show 0 < (b * sin θ - v) / 4 from div_pos (sub_pos.mpr h3) (by norm_num))
    (show 0 < 2 * (γ - b / π) * ρ from by have := sub_pos.mpr hγ; positivity))
  rw [lt_min_iff] at hsmall
  have hm : (K - ε) * cos θ + (C + ε) * (1 - cos θ) ≤ b * sin θ := by
    have h4 := hsmall.1
    unfold v at h4
    linarith only [hε, h4, mul_le_mul_of_nonneg_left (neg_one_le_cos θ) hε.le]
  have h5 := test (K - ε) (C + ε) b γ (by linarith) (by linarith) hb hγ hγ' hm
  linarith only [hsmall.2, h5]

end Sharpness

#print axioms Sharpness.log_step
#print axioms Sharpness.log_steps
#print axioms Sharpness.angular_limit
