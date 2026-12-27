import Sharpness.Rays
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sharp profile examples

Damped sines have a grid of zeros and peaks with absolute value one
after removing the exponential. No obstruction is inferred here from
the Fourier transform. These are examples for the analytic hypotheses.
-/

set_option autoImplicit false
open Real

namespace Sharpness

noncomputable def sine (k δ : ℝ) (z : ℂ) :=
  Complex.exp (-(k : ℂ) * z) * Complex.sin (((π * δ : ℝ) : ℂ) * z)

theorem sine_entire (k δ : ℝ) : Differentiable ℂ (sine k δ) := by
  unfold sine
  fun_prop

theorem norm_complex_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have hp : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have hn : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, Complex.mul_I_re]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (norm_sub_le _ _).trans ((add_le_add hp hn).trans_eq (by ring))

theorem norm_sine (k δ : ℝ) (z : ℂ) : ‖sine k δ z‖ =
    Real.exp (-k * z.re) * ‖Complex.sin (((π * δ : ℝ) : ℂ) * z)‖ := by
  simp [sine, Complex.norm_exp, Complex.mul_re]

theorem sine_bound (k : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ‖sine k δ z‖ ≤ Real.exp (-k * z.re + π * δ * |z.im|) := by
  rw [norm_sine, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply le_trans (norm_complex_sin_le _)
  simp [Complex.mul_im, abs_mul, abs_of_pos hδ, abs_of_pos Real.pi_pos]

theorem decay_mono {F : ℂ → ℂ} {k l : ℝ} (h : Decays F k) (hl : l ≤ k) :
    Decays F l := by
  obtain ⟨M, hM, hg⟩ := h
  refine ⟨M, hM, ?_⟩
  intro x hx
  refine (hg _ hx).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hM))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hl) hx)

theorem sine_decays (k : ℝ) {δ : ℝ} (hδ : 0 < δ) : Decays (sine k δ) k := by
  refine ⟨1, le_rfl, ?_⟩
  intro x _
  simpa using sine_bound k hδ x

theorem sine_grid (k : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    sine k δ ((n / δ : ℝ) : ℂ) = 0 := by
  have h : π * δ * (n / δ : ℝ) = (n : ℝ) * π := by field_simp
  rw [sine, ← Complex.ofReal_mul, h, ← Complex.ofReal_sin, Real.sin_nat_mul_pi,
    Complex.ofReal_zero, mul_zero]

theorem sine_peak (k : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ‖sine k δ (((1/2 + 2 * n) / δ : ℝ) : ℂ)‖ = Real.exp (-k * ((1/2 + 2 * n) / δ)) := by
  have h : π * δ * ((1/2 + 2 * n) / δ : ℝ) = π / 2 + n * (2 * π) := by field_simp
  rw [norm_sine, Complex.ofReal_re, ← Complex.ofReal_mul, h, ← Complex.ofReal_sin,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, Complex.ofReal_one, norm_one, mul_one]

theorem sine_rate (k : ℝ) {δ : ℝ} (hδ : 0 < δ) : HasRate (sine k δ) k := by
  refine ⟨fun _ h => decay_mono (sine_decays k hδ) h.le, ?_⟩
  rintro l ⟨M, hM, hg⟩
  by_contra! h
  have h' := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt (δ * (Real.log M / (l - k)))
  let x : ℝ := (1/2 + 2 * n) / δ
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : Real.log M / (l - k) < x := by
    dsimp [x]
    rw [lt_div_iff₀ hδ]
    linarith only [hn, show (0 : ℝ) ≤ n by positivity]
  have hbig : Real.log M < x * (l - k) := (div_lt_iff₀ h').mp hx'
  have hsmall := hg x hx.le
  rw [show ‖sine k δ x‖ = Real.exp (-k * x) from sine_peak k hδ n] at hsmall
  have hm := zero_lt_one.trans_le hM
  have hlog := Real.log_le_log (Real.exp_pos _) hsmall
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  linarith only [hbig, hlog]


/-- A two-coordinate support-function bound, with a nonnegative
right hand side. The sign of C-k is unrestricted. -/
theorem planar_bound {a b C : ℝ} (hC : 0 ≤ C) (h : a ^ 2 + b ^ 2 = C ^ 2) (z : ℂ) :
    a * z.re + b * |z.im| ≤ C * ‖z‖ := by
  have hz : z.re ^ 2 + |z.im| ^ 2 = ‖z‖ ^ 2 := by
    rw [sq_abs]
    linarith only [Complex.sq_norm_sub_sq_re z]
  have hsq : (a * z.re + b * |z.im|) ^ 2 ≤ (C * ‖z‖) ^ 2 := by
    rw [mul_pow, ← h, ← hz]
    linarith only [sq_nonneg (b * z.re - a * |z.im|)]
  nlinarith only [hsq, show 0 ≤ C * ‖z‖ by positivity]

theorem sine_envelope {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (hs : k ^ 2 + (π * δ) ^ 2 = π ^ 2) : Envelope (sine k δ) (π ^ 2 / (2 * k)) := by
  let C := π ^ 2 / (2 * k)
  have hc : 0 < C := by dsimp [C]; positivity
  have ht : (C - k) ^ 2 + (π * δ) ^ 2 = C ^ 2 := by
    have hide : 2 * C * k = π ^ 2 := by dsimp [C]; field_simp
    linarith only [hs, hide]
  intro m hm
  refine ⟨1, le_rfl, ?_⟩
  intro z
  rw [one_mul]
  apply le_trans (sine_bound k hδ z)
  apply Real.exp_le_exp.mpr
  have hz : 0 ≤ ‖z‖ - z.re :=
    sub_nonneg.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  apply le_trans _ (mul_le_mul_of_nonneg_right hm.le hz)
  linarith only [planar_bound hc.le ht z]

end Sharpness

#print axioms Sharpness.sine_entire
#print axioms Sharpness.sine_bound
#print axioms Sharpness.sine_grid
#print axioms Sharpness.sine_rate
#print axioms Sharpness.sine_envelope
