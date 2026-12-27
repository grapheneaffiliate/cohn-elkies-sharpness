import Sharpness.TypeBound
import Sharpness.Sine

/-!
# Optimal rates and actual lower uniform densities

The Fourier input is one implication for each direction. It applies
to each strictly positive attained decay estimate. No finite upper
bound on the rate or on either zero density is assumed.
-/

set_option autoImplicit false
open Real Set

namespace Sharpness

/-- Every available positive rate for J gives the global envelope
for F. The envelope allows arbitrarily small losses. -/
def FromPartner (F J : ℂ → ℂ) : Prop :=
  ∀ l : ℝ, 0 < l → Decays J l → Envelope F (π ^ 2 / (2 * l))

noncomputable def bestRate (F : ℂ → ℂ) := sSup {k : ℝ | Decays F k}
noncomputable def uniformDensity (F : ℂ → ℂ) := sSup {δ : ℝ | LowerDensity F δ}

theorem exchange {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    π ^ 2 / (2 * l) < m ↔ π ^ 2 / (2 * m) < l := by
  rw [div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  rw [show m * (2 * l) = l * (2 * m) by ring]

theorem FromPartner.at_best {F J : ℂ → ℂ} {l : ℝ} (h : FromPartner F J)
    (hl : 0 < l) (hr : HasRate J l) : Envelope F (π ^ 2 / (2 * l)) := by
  intro m hm
  have hm' := (show 0 < π ^ 2 / (2 * l) by positivity).trans hm
  obtain ⟨b, hb, hbl⟩ := exists_between ((exchange hl hm').mp hm)
  have hb0 := (show 0 < π ^ 2 / (2 * m) by positivity).trans hb
  exact h b hb0 (hr.1 b hbl) m ((exchange hb0 hm').mpr hb)

theorem FromPartner.bounded_rates {F J : ℂ → ℂ} {δ : ℝ} (h : FromPartner F J)
    (hf : Differentiable ℂ F) (hd : 0 < δ) (hz : LowerDensity F δ) :
    BddAbove {l : ℝ | Decays J l} := by
  refine ⟨π ^ 2 / (2 * δ), ?_⟩
  intro l hl
  rcases le_or_gt l 0 with h₁ | h₁
  · exact h₁.trans (by positivity)
  have he := density_le_type hf (by positivity) (h l h₁ hl) hz
  exact le_of_not_gt (fun hbad => he.not_gt ((exchange hd h₁).mp hbad))

theorem rate_optimal {F : ℂ → ℂ} {k : ℝ} (hk : 0 < k) (hf : Decays F k)
    (hb : BddAbove {t : ℝ | Decays F t}) :
    0 < bestRate F ∧ HasRate F (bestRate F) := by
  have hn : {t : ℝ | Decays F t}.Nonempty := ⟨k, hf⟩
  refine ⟨hk.trans_le (le_csSup hb hf), ?_, fun _ h => le_csSup hb h⟩
  intro t ht
  obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup hn ht
  exact decay_mono hr htr.le

theorem density_optimal {F : ℂ → ℂ} {δ C : ℝ} (hf : Differentiable ℂ F)
    (hd : 0 < δ) (hz : LowerDensity F δ) (hc : 0 ≤ C) (hg : Envelope F C) :
    0 < uniformDensity F ∧ IsGreatest {t : ℝ | LowerDensity F t} (uniformDensity F) := by
  have hb : BddAbove {t : ℝ | LowerDensity F t} :=
    ⟨C, fun _ h => density_le_type hf hc hg h⟩
  have hn : {t : ℝ | LowerDensity F t}.Nonempty := ⟨δ, hz⟩
  refine ⟨hd.trans_le (le_csSup hb hz), ?_, fun _ h => le_csSup hb h⟩
  intro a ha ha'
  obtain ⟨b, hb, hab⟩ := exists_lt_of_lt_csSup hn ha'
  exact hb a ha hab

/-- The analytic result in terms of canonical quantities. The
conclusions give genuine real bounds for both sets of exponents,
even though sSup itself is total in Lean. -/
theorem optimal_profiles {F J : ℂ → ℂ} {k l α β : ℝ}
    (hf : Differentiable ℂ F) (hj : Differentiable ℂ J)
    (gf : FromPartner F J) (gj : FromPartner J F)
    (hk : 0 < k) (hl : 0 < l) (ha : 0 < α) (hb : 0 < β)
    (df : Decays F k) (dj : Decays J l)
    (zf : LowerDensity F α) (zj : LowerDensity J β) :
    0 < bestRate F ∧ 0 < bestRate J ∧
    HasRate F (bestRate F) ∧ HasRate J (bestRate J) ∧
    0 < uniformDensity F ∧ 0 < uniformDensity J ∧
    IsGreatest {t : ℝ | LowerDensity F t} (uniformDensity F) ∧
    IsGreatest {t : ℝ | LowerDensity J t} (uniformDensity J) ∧
    bestRate F * bestRate J / π ^ 2 + uniformDensity F * uniformDensity J ≤ 1 := by
  obtain ⟨hK, rf⟩ := rate_optimal hk df (gj.bounded_rates hj hb zj)
  obtain ⟨hL, rj⟩ := rate_optimal hl dj (gf.bounded_rates hf ha zf)
  have Gf := gf.at_best hL rj
  have Gj := gj.at_best hK rf
  obtain ⟨hA, af⟩ := density_optimal hf ha zf (by positivity) Gf
  obtain ⟨hB, aj⟩ := density_optimal hj hb zj (by positivity) Gj
  exact ⟨hK, hL, rf, rj, hA, hB, af, aj, density_from_analytic_data hf hj hK hL hA hB
    rf rj Gf Gj af.1 aj.1⟩

theorem profile_bound {F J : ℂ → ℂ} {k l α β : ℝ}
    (hf : Differentiable ℂ F) (hj : Differentiable ℂ J)
    (gf : FromPartner F J) (gj : FromPartner J F)
    (hk : 0 < k) (hl : 0 < l) (ha : 0 < α) (hb : 0 < β)
    (df : Decays F k) (dj : Decays J l)
    (zf : LowerDensity F α) (zj : LowerDensity J β) :
    k * l / π ^ 2 + α * β ≤ 1 := by
  obtain ⟨hK, hL, rf, rj, hA, hB, af, aj, main⟩ :=
    optimal_profiles hf hj gf gj hk hl ha hb df dj zf zj
  apply le_trans _ main
  exact add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul (rf.2 k df) (rj.2 l dj) hl.le hK.le)
      (sq_nonneg π)) (mul_le_mul (af.2 zf) (aj.2 zj) hb.le hA.le)

end Sharpness

#print axioms Sharpness.FromPartner.at_best
#print axioms Sharpness.FromPartner.bounded_rates
#print axioms Sharpness.rate_optimal
#print axioms Sharpness.density_optimal
#print axioms Sharpness.optimal_profiles
#print axioms Sharpness.profile_bound
