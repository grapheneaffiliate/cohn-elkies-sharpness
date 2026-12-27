import Sharpness.Rays

/-!
# Global decay from expanding Jensen disks

The initial segment uses the original ray estimate. A possible zero
at the center is handled before applying any logarithm inequality.
-/

set_option autoImplicit false
open Real

namespace Sharpness

theorem gain_on_ray {F : ℂ → ℂ} {k M ρ b γ L : ℝ}
    (old : Decays F k) (hρ : 0 < ρ) (hL : 0 < L) (hγ : b / π < γ)
    (gain : ∀ x : ℝ, 0 < x → L ≤ ρ * x → tilt F k x ≠ 0 →
      log ‖tilt F k x‖ + 2 * γ * (ρ * x - L) ≤ log M + 2 * b * (ρ * x) / π) :
    Decays F (k + 2 * (γ - b / π) * ρ) := by
  obtain ⟨D, hD, hd⟩ := old
  let q := 2 * (γ - b / π) * ρ
  have hq : 0 < q := mul_pos (mul_pos (by norm_num) (sub_pos.mpr hγ)) hρ
  let A := D * Real.exp (q * (L / ρ))
  let B := Real.exp (Real.log M + 2 * γ * L)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hD (Real.one_le_exp (by positivity))
  refine ⟨max A B, le_trans hA (le_max_left _ _), ?_⟩
  intro x hx
  rw [← tilt_norm_real]
  have eq : ‖tilt F (k + q) x‖ = ‖tilt F k x‖ * Real.exp (q * x) := by
    rw [norm_tilt, norm_tilt, Complex.ofReal_re, add_mul, Real.exp_add]
    exact (mul_assoc _ _ _).symm
  rw [eq]
  rcases le_total (ρ * x) L with h | h
  · have h₁ : x ≤ L / ρ := (le_div_iff₀ hρ).mpr (by rwa [mul_comm])
    have h₂ : ‖tilt F k x‖ ≤ D := tilt_norm_real.mpr (hd x hx)
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul h₂ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁ hq.le))
      (Real.exp_pos _).le (by linarith only [hD])
  · have hx' : 0 < x := pos_of_mul_pos_right (hL.trans_le h) hρ.le
    refine le_trans ?_ (le_max_right _ _)
    rcases eq_or_ne (tilt F k x) 0 with hz | hz
    · rw [hz, norm_zero, zero_mul]
      exact (Real.exp_pos _).le
    have hg := gain x hx' h hz
    have h₁ : Real.log ‖tilt F k x‖ + q * x ≤ Real.log M + 2 * γ * L := by
      dsimp [q]
      rw [div_eq_mul_inv] at hg
      rw [div_eq_mul_inv]
      linarith only [hg]
    have h₂ := Real.exp_le_exp.mpr h₁
    rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr hz)] at h₂
    exact h₂

/-- This interface is discharged by Jensen's formula and the
Phragmén–Lindelöf bound. It separates all quantifiers from the
subsequent optimization. -/
def JensenDisks (F : ℂ → ℂ) (K C d : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < π → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ k m b γ : ℝ, k < K → C < m → 0 < b → b / π < γ → γ < d →
      k * cos θ + m * (1 - cos θ) ≤ b * sin θ →
      ∃ M L : ℝ, 0 < L ∧ ∀ x : ℝ, 0 < x → L ≤ ρ * x → tilt F k x ≠ 0 →
        Real.log ‖tilt F k x‖ + 2 * γ * (ρ * x - L) ≤ Real.log M + 2 * b * (ρ * x) / π

theorem indicator_of_disks {F : ℂ → ℂ} {K J d : ℝ} (hd : 0 < d) (rate : HasRate F K)
    (disks : JensenDisks F K (π ^ 2 / (2 * J)) d) : Indicator K J d := by
  intro θ hθ hπ
  obtain ⟨ρ, hρ, disks'⟩ := disks θ hθ hπ
  rw [show π ^ 2 * (1 - cos θ) / (2 * J) = π ^ 2 / (2 * J) * (1 - cos θ) by ring]
  refine angular_limit hd hρ hθ hπ ?_
  intro k m b γ hk hm hb hγ hγ' ht
  obtain ⟨M, L, hL, gain⟩ := disks' k m b γ hk hm hb hγ hγ' ht
  exact rate.2 _ (gain_on_ray (rate.1 _ hk) hρ hL hγ gain)

end Sharpness

#print axioms Sharpness.gain_on_ray
#print axioms Sharpness.indicator_of_disks
