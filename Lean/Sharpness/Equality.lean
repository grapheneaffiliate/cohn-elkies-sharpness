import Sharpness.Waves

/-!
# Equality for genuine radial Fourier pairs

All four extrema in the optimal inequality are evaluated. The construction
works with any positive rates on the normalized quarter circle and any
unit vector in a real finite-dimensional inner product space.
-/

set_option autoImplicit false
open Real MeasureTheory
open scoped FourierTransform

namespace Sharpness

private theorem pair_eq {k a b : ℝ} (hk : 0 < k) (ha : k ≤ a) (hb : k ≤ b)
    (hu : a * b ≤ k * k) : a = k ∧ b = k := by
  constructor
  · refine le_antisymm ?_ ha
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hb (hk.le.trans ha)).trans hu) hk
  · refine le_antisymm ?_ hb
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right ha (hk.le.trans hb)).trans hu) hk

theorem saturate {k δ a b u v : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (hs : k * k / π ^ 2 + δ * δ = 1) (ha : k ≤ a) (hb : k ≤ b) (hu : δ ≤ u) (hv : δ ≤ v)
    (upper : a * b / π ^ 2 + u * v ≤ 1) : a = k ∧ b = k ∧ u = δ ∧ v = δ := by
  have huv := mul_le_mul hu hv hδ.le (hδ.le.trans hu)
  have h : a * b ≤ k * k := by
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < π ^ 2)).mp
    linarith only [upper, hs, huv]
  obtain ⟨rfl, rfl⟩ := pair_eq hk ha hb h
  exact ⟨rfl, rfl, pair_eq hδ hu hv (by linarith only [hs, upper])⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {k δ : ℝ}

theorem wave_zeros (hk : 0 < k) (hδ : 0 < δ) (hs : k ^ 2 + (π * δ) ^ 2 = π ^ 2)
    {e : V} (he : ‖e‖ = 1) :
    LowerDensity (transformProfile (𝓕 (wave k δ : V → ℂ)) e) δ := by
  have p := (wave_data hk hδ hs he).profiles
  apply shifted_zeros hδ (show (0:ℝ) < 1 by norm_num) p.entireF
  · obtain ⟨x, hx⟩ := wave_nonzero k hδ he
    exact ⟨_, (p.left x).trans_ne hx⟩
  · intro i
    have ht : 0 ≤ ((i : ℝ) + 1) / δ := by positivity
    have h : IsProfile (wave k δ : V → ℂ) (sine k δ) := fun _ => rfl
    rw [p.left.at_radius he ht, ← h.at_radius he ht]
    simpa using sine_grid k hδ (i+1)

/-- Every density strictly between zero and one occurs in an equality
example, with both rates and both densities attained. -/
theorem radial_equality (hk : 0 < k) (hδ : 0 < δ) (hs : k ^ 2 + (π * δ) ^ 2 = π ^ 2)
    {e : V} (he : ‖e‖ = 1) :
    let f := (wave k δ : V → ℂ)
    let F := transformProfile (𝓕 f) e
    let J := transformProfile f e
    FourierData f e k k ∧ (∃ x, f x ≠ 0) ∧ LowerDensity F δ ∧ LowerDensity J δ ∧
    bestRate F = k ∧ bestRate J = k ∧ uniformDensity F = δ ∧ uniformDensity J = δ ∧
    bestRate F * bestRate J / π ^ 2 + uniformDensity F * uniformDensity J = 1 := by
  have hf := wave_data hk hδ hs he
  have zf := wave_zeros hk hδ hs he
  have zj := wave_fourier_zeros hk hδ hs he
  obtain ⟨_, _, rf, rj, _, _, af, aj, bound⟩ := radial_density hf hδ hδ zf zj
  have hval := (sharp_family hk hδ hs).2.2.2.2
  obtain ⟨h1, h2, h3, h4⟩ := saturate hk hδ hval (rf.2 k hf.profiles.rateF)
    (rj.2 k hf.profiles.rateJ) (af.2 zf) (aj.2 zj) bound
  refine ⟨hf, wave_nonzero k hδ he, zf, zj, h1, h2, h3, h4, ?_⟩
  rw [h1, h2, h3, h4]
  exact hval

noncomputable def sharpWave (x : ℝ) := wave (4 * π / 5) (3 / 5) x

/-- An unconditional witness with a phase shift on the Fourier side. -/
theorem radial_witness :
    FourierData sharpWave 1 (4 * π / 5) (4 * π / 5) ∧
    (∃ x, sharpWave x ≠ 0) ∧
    LowerDensity (transformProfile (𝓕 sharpWave) 1) (3 / 5) ∧
    LowerDensity (transformProfile sharpWave 1) (3 / 5) := by
  obtain ⟨a, b, c, d, _⟩ := radial_equality (k := 4 * π / 5) (δ := 3 / 5)
    (by positivity) (by norm_num) (by ring) (show ‖(1:ℝ)‖ = 1 by simp)
  exact ⟨a, b, c, d⟩

theorem radial_reject :
    ¬ LowerDensity (transformProfile sharpWave 1) (4 / 5) := by
  intro h
  obtain ⟨hdata, _, zf, _⟩ := radial_witness
  have hb := radial_bound hdata (by norm_num) (by norm_num) zf h
  have he := sharp_example.2.2.2.2
  linarith only [hb, he]

end Sharpness

#print axioms Sharpness.saturate
#print axioms Sharpness.wave_zeros
#print axioms Sharpness.radial_equality
#print axioms Sharpness.radial_witness
#print axioms Sharpness.radial_reject
