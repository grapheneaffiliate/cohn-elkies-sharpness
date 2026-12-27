import Sharpness.CEQuiet

/-! The normalized optimizer has a strict global maximum at the origin. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open MeasureTheory
open scoped FourierTransform RealInnerProductSpace
namespace Sharpness.Packing

variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

private theorem peak_integral (hf : IntegrableOptimizer r f) (x : Space d) :
    (∫ w, phase w x * 𝓕 f w) = f x := by
  calc
    _ = 𝓕 (𝓕 f) x := by
      rw [Real.fourier_eq']
      simp only [phase,smul_eq_mul]
    _ = f x := congrFun hf.inversion x

private theorem peak_identity (hf : IntegrableOptimizer r f) {x : Space d}
    (hx : 1 ≤ (f x).re) (w : Space d) : phase w x * 𝓕 f w = 𝓕 f w := by
  let g (u : Space d) := phase u x * 𝓕 f u
  have hg : Continuous g := by
    have hphase : Continuous (fun u => phase u x) := by unfold phase; fun_prop
    exact hphase.mul hf.contHat
  have hnorm (u : Space d) : ‖g u‖ = (𝓕 f u).re := by
    have he : ((𝓕 f u).re : ℂ) = 𝓕 f u := Complex.ext rfl (hf.realHat u).symm
    have hp : ‖phase u x‖ = 1 := by simp [phase,Complex.norm_exp]
    rw [show g u = phase u x * 𝓕 f u by rfl,norm_mul,hp,one_mul]
    exact (congrArg norm he.symm).trans (Complex.norm_of_nonneg (hf.nonneg u))
  have hi : Integrable g := hf.intHat.norm.mono' hg.aestronglyMeasurable
    (.of_forall fun u => (hnorm u).trans_le (Complex.re_le_norm _))
  have hle (u : Space d) : 0 ≤ (𝓕 f u).re - (g u).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hnorm u))
  have heq : (𝓕 f w).re - (g w).re = 0 := by
    by_contra hn
    have h₁ : Integrable (fun u => (𝓕 f u).re) := hf.intHat.re
    have h₂ : Integrable (fun u => (g u).re) := hi.re
    have hpos : 0 < ∫ u, (𝓕 f u).re - (g u).re :=
      integral_pos_of_integrable_nonneg_ne_zero (x:=w)
        (hf.contHat.re.sub hg.re) (h₁.sub h₂) hle hn
    have hz : (∫ u, 𝓕 f u) = 1 := by
      simpa [phase,hf.origin] using peak_integral hf 0
    have he₁ : (∫ u, (𝓕 f u).re) = (∫ u, 𝓕 f u).re := integral_re hf.intHat
    have he₂ : (∫ u, (g u).re) = (∫ u, g u).re := integral_re hi
    rw [integral_sub h₁ h₂,he₁,he₂,hz,Complex.one_re,
      show (∫ u, g u) = f x from peak_integral hf x] at hpos
    exact (not_lt_of_ge hx) (sub_pos.mp hpos)
  change g w = 𝓕 f w
  apply Complex.ext (sub_eq_zero.mp heq).symm
  rw [hf.realHat]
  have hsq := Complex.sq_norm (g w)
  rw [hnorm,Complex.normSq_apply,sub_eq_zero.mp heq] at hsq
  exact sq_eq_zero_iff.mp (by linarith only [hsq])

theorem IntegrableOptimizer.strict_peak (hf : IntegrableOptimizer r f)
    (_hr : 0 < r) {x : Space d} (hx : x ≠ 0) : (f x).re < 1 := by
  by_contra! h
  have hmul (w : Space d) (n : ℕ) : phase w (n • x) * 𝓕 f w = 𝓕 f w := by
    induction n with
    | zero => simp [phase]
    | succ n ih =>
      have ha : phase w (n • x + x) = phase w (n • x) * phase w x := by
        simp only [phase,inner_add_right,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
      rw [succ_nsmul,ha,mul_assoc,peak_identity hf h w,ih]
  obtain ⟨n,hn⟩ := exists_nat_gt (r/‖x‖)
  have hnx : r ≤ ‖n • x‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hx) |>.mp hn).le
  have hzero : f (n • x) = 1 := by
    rw [← peak_integral hf]
    simp_rw [hmul]
    simpa [phase,hf.origin] using peak_integral hf 0
  have hneg := hf.tail _ hnx
  rw [hzero,Complex.one_re] at hneg
  exact (zero_lt_one.trans_le hneg).false

#print axioms IntegrableOptimizer.strict_peak
end Sharpness.Packing
