import Sharpness.Optimal
import Sharpness.Examples

/-!
# Positive instances, optimal values and the two clamped meshes

This supplies witnesses also for the formulation which derives the
finiteness of the optimal rates.
-/

set_option autoImplicit false
open Real

namespace Sharpness

theorem partner_of_rate {F J : ℂ → ℂ} {l : ℝ}
    (rl : HasRate J l) (g : Envelope F (π ^ 2 / (2 * l))) :
    FromPartner F J := by
  intro a ha hd m hm
  exact g m (lt_of_le_of_lt (div_le_div_of_nonneg_left (sq_nonneg π)
    (by positivity) (mul_le_mul_of_nonneg_left (rl.2 a hd) (by norm_num))) hm)

theorem optimal_sine {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (hs : k ^ 2 + (π * δ) ^ 2 = π ^ 2) :
    FromPartner (sine k δ) (sine k δ) ∧
    bestRate (sine k δ) = k ∧ uniformDensity (sine k δ) = δ := by
  obtain ⟨hf, rf, gf, zf, hsat⟩ := sharp_family hk hδ hs
  have p := partner_of_rate rf gf
  have d := sine_decays k hδ
  obtain ⟨_, _, hkr, _, _, _, ha, _, hb⟩ :=
    optimal_profiles hf hf p p hk hk hδ hδ d d zf zf
  have he : bestRate (sine k δ) = k := by
    apply le_antisymm _ (hkr.2 k d)
    by_contra! h
    obtain ⟨b, hb', hk'⟩ := exists_between h
    exact hb'.not_ge (rf.2 b (hkr.1 b hk'))
  refine ⟨p, he, le_antisymm ?_ (ha.2 zf)⟩
  rw [he] at hb
  by_contra! h
  have hg := mul_self_lt_mul_self hδ.le h
  linarith only [hb, hsat, hg]

theorem exact_sine_values :
    FromPartner sharpProfile sharpProfile ∧
    bestRate sharpProfile = 4 * π / 5 ∧ uniformDensity sharpProfile = 3 / 5 :=
  optimal_sine (by positivity) (by norm_num) (by ring)

theorem positive_rate_mesh {F J : ℂ → ℂ} {k l A B : ℝ} {u v : ℕ → ℝ}
    (hf : Differentiable ℂ F) (hj : Differentiable ℂ J)
    (gf : FromPartner F J) (gj : FromPartner J F)
    (hk : 0 < k) (hl : 0 < l) (ha : 0 < A) (hb : 0 < B)
    (df : Decays F k) (dj : Decays J l)
    (nf : ∃ w, F w ≠ 0) (nj : ∃ w, J w ≠ 0)
    (mu : Mesh u A) (mv : Mesh v B)
    (zf : ∀ i, F (u i) = 0 ∧ deriv F (u i) = 0)
    (zj : ∀ i, J (v i) = 0 ∧ deriv J (v i) = 0) :
    4 < A * B := by
  have hu := mu.clamped ha hf nf zf
  have hv := mv.clamped hb hj nj zj
  have h := profile_bound hf hj gf gj hk hl (by positivity) (by positivity) df dj hu hv
  have he : 4 / (A * B) < 1 := by
    rw [show 4 / (A * B) = 2 / A * (2 / B) by field_simp; ring]
    linarith only [h, show 0 < k * l / π ^ 2 by positivity]
  simpa using (div_lt_iff₀ (mul_pos ha hb)).mp he

end Sharpness

#print axioms Sharpness.partner_of_rate
#print axioms Sharpness.optimal_sine
#print axioms Sharpness.exact_sine_values
#print axioms Sharpness.positive_rate_mesh
