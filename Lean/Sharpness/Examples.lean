import Sharpness.Density
import Sharpness.Mesh
import Sharpness.Sine

/-!
# Mesh obstruction and an equality witness

The profiles in the last example satisfy all the analytic
hypotheses. The theorem does not require the profiles to be
related by a Fourier transform.
-/

set_option autoImplicit false
open Real

namespace Sharpness

theorem HasRate.nonzero {F : ℂ → ℂ} {k : ℝ} (h : HasRate F k) : ∃ w, F w ≠ 0 := by
  by_contra! hz
  have hd : Decays F (k + 1) := by
    refine ⟨1, le_rfl, ?_⟩
    intro x _
    rw [hz, norm_zero, one_mul]
    exact (Real.exp_pos _).le
  linarith only [h.2 _ hd]

theorem paired_mesh {F J : ℂ → ℂ} {k l A B : ℝ} {u v : ℕ → ℝ}
    (hf : Differentiable ℂ F) (hj : Differentiable ℂ J)
    (hk : 0 < k) (hl : 0 < l) (ha : 0 < A) (hb : 0 < B)
    (rk : HasRate F k) (rl : HasRate J l)
    (gf : Envelope F (π ^ 2 / (2 * l))) (gj : Envelope J (π ^ 2 / (2 * k)))
    (mu : Mesh u A) (mv : Mesh v B)
    (zf : ∀ i, F (u i) = 0 ∧ deriv F (u i) = 0)
    (zj : ∀ i, J (v i) = 0 ∧ deriv J (v i) = 0) :
    4 < A * B :=
  clamped_gap hk hl ha hb
    (indicator_of_entire hf hl (by positivity) rk gf (mu.clamped ha hf rk.nonzero zf))
    (indicator_of_entire hj hk (by positivity) rl gj (mv.clamped hb hj rl.nonzero zj))

theorem sine_density (k : ℝ) {δ : ℝ} (hδ : 0 < δ) : LowerDensity (sine k δ) δ := by
  let t := fun n : ℕ => (((n + 1 : ℕ) : ℝ) / δ)
  have hm : Mesh t (1 / δ) := by
    constructor
    · dsimp [t]
      positivity
    · intro m n h
      exact div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ h) hδ
    · intro x
      obtain ⟨n, hn⟩ := exists_nat_gt (x * δ)
      refine ⟨n, (le_div_iff₀ hδ).mpr ?_⟩
      push_cast
      linarith
    · intro i
      dsimp [t]
      push_cast
      exact (add_div _ _ _).le
  have hd := hm.density (by positivity) (by decide : 0 < (1:ℕ))
    (sine_entire k δ) (sine_rate k hδ).nonzero
    (fun i => one_le_order (sine_entire k δ) (sine_grid k hδ (i+1)))
  simpa using hd

/-- Sharpness for the analytic theorem on the whole positive quarter circle. -/
theorem sharp_family {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (hs : k ^ 2 + (π * δ) ^ 2 = π ^ 2) :
    Differentiable ℂ (sine k δ) ∧ HasRate (sine k δ) k ∧
    Envelope (sine k δ) (π ^ 2 / (2 * k)) ∧ LowerDensity (sine k δ) δ ∧
    k * k / π ^ 2 + δ * δ = 1 := by
  refine ⟨sine_entire k δ, sine_rate k hδ, sine_envelope hk hδ hs, sine_density k hδ, ?_⟩
  have hp := Real.pi_pos
  field_simp
  linarith only [hs]

noncomputable def sharpProfile := sine (4 * π / 5) (3 / 5)

theorem sharp_example :
    Differentiable ℂ sharpProfile ∧ HasRate sharpProfile (4 * π / 5) ∧
    Envelope sharpProfile (π ^ 2 / (2 * (4 * π / 5))) ∧ LowerDensity sharpProfile (3 / 5) ∧
    (4 * π / 5) * (4 * π / 5) / π ^ 2 + (3 : ℝ) / 5 * (3 / 5) = 1 :=
  sharp_family (by positivity) (by norm_num) (by ring)

theorem sharp_reject : ¬ LowerDensity sharpProfile (4 / 5) := by
  intro h
  obtain ⟨hf, rk, gf, _, _⟩ := sharp_example
  exact sector_reject (indicator_of_entire hf (by positivity) (by norm_num) rk gf h)

end Sharpness

#print axioms Sharpness.paired_mesh
#print axioms Sharpness.sine_density
#print axioms Sharpness.sharp_family
#print axioms Sharpness.sharp_example
#print axioms Sharpness.sharp_reject
