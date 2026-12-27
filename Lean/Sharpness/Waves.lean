import Sharpness.Atoms

/-!
# Fourier-side zero progressions

The transformation of the two Gaussian summands can add a phase shift.
A single lower uniform density works in every dimension.
-/

set_option autoImplicit false
open Real MeasureTheory
open scoped FourierTransform

namespace Sharpness

theorem shifted_zeros {F : ℂ → ℂ} {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hf : Differentiable ℂ F) (hn : ∃ z, F z ≠ 0)
    (hz : ∀ n : ℕ, F (((n + s) / δ : ℝ) : ℂ) = 0) : LowerDensity F δ := by
  let u := fun n : ℕ => ((n : ℝ) + s) / δ
  have hm : Mesh u (1 / δ) := by
    constructor
    · dsimp [u]
      positivity
    · intro m n h
      exact div_lt_div_of_pos_right (add_lt_add_left (by exact_mod_cast h) s) hδ
    · intro t
      obtain ⟨n, hn'⟩ := exists_nat_gt (t * δ)
      exact ⟨n, (le_div_iff₀ hδ).mpr (by linarith)⟩
    · intro i
      dsimp [u]
      push_cast
      exact le_of_eq (by ring)
  have hd := hm.density (by positivity) (by decide : 0 < (1:ℕ)) hf hn
    (fun i => one_le_order hf (hz i))
  simpa using hd

noncomputable def offset (z : ℂ) := 1 + z.arg / (2 * π)

theorem offset_pos (z : ℂ) : 0 < offset z := by
  have hp := Real.pi_pos
  unfold offset
  have h : -1 < z.arg / (2 * π) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * π)]
    linarith [Complex.neg_pi_lt_arg z]
  linarith

theorem phase_shift {z : ℂ} (hz : ‖z‖ = 1) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Complex.exp (2 * ((π * δ : ℝ) : ℂ) *
      (((n + offset z) / δ : ℝ) : ℂ) * Complex.I) = z := by
  have hd : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  rw [show 2 * ((π * δ : ℝ) : ℂ) * (((n + offset z) / δ : ℝ) : ℂ) * Complex.I =
      ((n+1 : ℕ) : ℂ) * (2 * (π : ℂ) * Complex.I) + (z.arg : ℂ) * Complex.I by
        unfold offset
        push_cast
        field_simp
        ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem IsProfile.at_radius {f : V → ℂ} {F : ℂ → ℂ} (h : IsProfile f F)
    {e : V} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    F t = f (Real.sqrt t • e) := by
  rw [← h _, norm_smul, he, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]

theorem wave_nonzero (k : ℝ) {δ : ℝ} (hδ : 0 < δ) {e : V} (he : ‖e‖ = 1) :
    ∃ x : V, wave k δ x ≠ 0 := by
  let t : ℝ := (1/2 + 2 * (0 : ℕ)) / δ
  have h : IsProfile (wave k δ : V → ℂ) (sine k δ) := fun _ => rfl
  refine ⟨Real.sqrt t • e, ?_⟩
  rw [← h.at_radius he (show 0 ≤ t by dsimp [t]; positivity), ← norm_ne_zero_iff,
    sine_peak k hδ 0]
  exact (Real.exp_pos _).ne'

omit [InnerProductSpace ℝ V] in
theorem gaussianAtom_swap {δ : ℝ} (hδ : 0 < δ) (k : ℝ) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ)
    {x : V} (hx : ‖x‖ ^ 2 = (n + offset z) / δ) :
    gaussianAtom (minus k δ) x = z * gaussianAtom (plus k δ) x := by
  have h := phase_shift hz hδ n
  rw [← hx] at h
  rw [gaussianAtom, gaussianAtom, ← h, ← Complex.exp_add, minus, plus]
  congr 1
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {k δ : ℝ}

theorem wave_data (hk : 0 < k) (hδ : 0 < δ) (hs : k ^ 2 + (π * δ) ^ 2 = π ^ 2)
    {e : V} (he : ‖e‖ = 1) : FourierData (wave k δ) e k k := by
  have h : IsProfile (wave k δ : V → ℂ) (sine k δ) := fun _ => rfl
  refine ⟨he, ?_, ?_, hk, hk, (h.decay_iff he _).mpr (sine_decays k hδ), ?_⟩
  · exact (sine_entire k δ).continuous.comp (by fun_prop :
      Continuous (fun x : V => ((‖x‖ ^ 2 : ℝ) : ℂ)))
  · intro x y hxy
    change ‖x‖ = ‖y‖ at hxy
    simp only [wave, hxy]
  · refine ⟨1, le_rfl, ?_⟩
    intro x
    obtain ⟨hp, hm⟩ := norm_plus_minus hs
    rw [wave_transform hk hs, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    refine le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by norm_num)) ?_
    rw [norm_mul, norm_mul, norm_factor hp, norm_factor hm, norm_gaussianAtom, norm_gaussianAtom,
      show (plus k δ).re = k by simp [plus], show (minus k δ).re = k by simp [minus]]
    exact le_of_eq (by ring)

theorem wave_fourier_zeros (hk : 0 < k) (hδ : 0 < δ)
    (hs : k ^ 2 + (π * δ) ^ 2 = π ^ 2) {e : V} (he : ‖e‖ = 1) :
    LowerDensity (transformProfile (wave k δ) e) δ := by
  let n := Module.finrank ℝ V
  let Z := factor n (plus k δ)
  let Y := factor n (minus k δ)
  obtain ⟨hp, hm⟩ := norm_plus_minus hs
  have hZ : ‖Z‖ = 1 := norm_factor hp n
  have hY : ‖Y‖ = 1 := norm_factor hm n
  have hu : ‖Y / Z‖ = 1 := by rw [norm_div, hZ, hY, div_one]
  have p := (wave_data hk hδ hs he).profiles
  apply shifted_zeros hδ (offset_pos (Y / Z)) p.entireJ
  · by_contra! hz
    have heq : 𝓕 (wave k δ : V → ℂ) = (fun _ => 0) :=
      funext fun x => (p.right x).symm.trans (hz _)
    obtain ⟨x, hx⟩ := wave_nonzero k hδ he
    apply hx
    rw [← p.left x, heq]
    simp [transformProfile, descend, fourierLine, integrand]
  · intro i
    have hpos := offset_pos (Y / Z)
    have ht : 0 ≤ ((i : ℝ) + offset (Y / Z)) / δ := by positivity
    rw [p.right.at_radius he ht, wave_transform hk hs]
    have hne : Z ≠ 0 := norm_ne_zero_iff.mp (hZ.trans_ne one_ne_zero)
    let x := Real.sqrt (((i : ℝ) + offset (Y / Z)) / δ) • e
    have hx : ‖x‖ ^ 2 = ((i : ℝ) + offset (Y / Z)) / δ := by
      unfold x
      rw [norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
    change (Z * gaussianAtom (minus k δ) x - Y * gaussianAtom (plus k δ) x) * _ = 0
    rw [gaussianAtom_swap hδ k hu i hx, ← mul_assoc, mul_div_cancel₀ Y hne, sub_self, zero_mul]

end Sharpness

#print axioms Sharpness.shifted_zeros
#print axioms Sharpness.wave_nonzero
#print axioms Sharpness.wave_data
#print axioms Sharpness.wave_fourier_zeros
