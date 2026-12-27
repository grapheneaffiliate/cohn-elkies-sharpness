import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Absolute convergence and evaluation of the Gaussian Mellin integral

At each positive radius the change of variable u = πr²t turns the
inner kernel into a constant multiple of Euler's gamma integrand.
The same substitution on its norm establishes the Fubini hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Sharpness.Mellin
open MeasureTheory Set
open scoped Real

variable {k : ℕ} {s : ℂ} {r t : ℝ}

def gaussKernel (k : ℕ) (f : ℝ → ℂ) (s : ℂ) (t r : ℝ) : ℂ :=
  (t : ℂ)^(s-1) * ((r : ℂ)^(2*k-1 : ℕ) * f r *
    Complex.exp (-((π:ℂ) * t) * (r:ℂ)^2))

private def core (s : ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-u) : ℂ) * (u:ℂ)^(s-1)

private def radial (k : ℕ) (f : ℝ → ℂ) (s : ℂ) (r : ℝ) : ℂ :=
  (π:ℂ)^(-s) * ((r:ℂ)^(2*(k:ℂ)-2*s-1) * f r)

private theorem radial_power (hk : 0 < k) (hr : 0 < r) (s : ℂ) :
    (π:ℂ)^(-s) * (r:ℂ)^(2*(k:ℂ)-2*s-1) * ((π*r^2 : ℝ):ℂ)^s =
      (r:ℂ)^(2*k-1 : ℕ) := by
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsq : ((r^2 : ℝ):ℂ)^s = (r:ℂ)^(2*s) := by
    simpa only [Real.rpow_two,Complex.ofReal_ofNat] using
      (Complex.cpow_mul_ofReal_nonneg hr.le 2 s).symm
  have hexp : (2*(k:ℂ)-2*s-1) + 2*s = ((2*k-1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*k)]
    push_cast
    ring
  rw [Complex.ofReal_mul,Complex.ofReal_mul_cpow Real.pi_pos.le,hsq,mul_mul_mul_comm,
    ← Complex.cpow_add _ _ hπ,neg_add_cancel,Complex.cpow_zero,one_mul,
    ← Complex.cpow_add _ _ hr0,hexp,Complex.cpow_natCast]

private theorem core_scale {a : ℝ} (ha : 0 < a) (s : ℂ) (t : ℝ) :
    a • core s (a*t) = (a:ℂ)^s * (t:ℂ)^(s-1) * Real.exp (-(a*t)) := by
  have h : (a:ℂ) * (a:ℂ)^(s-1) = (a:ℂ)^s := by
    calc
      _ = (a:ℂ)^(1:ℂ) * (a:ℂ)^(s-1) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'),
        show (1:ℂ)+(s-1) = s by ring]
  rw [Complex.real_smul,core,Complex.ofReal_mul,Complex.ofReal_mul_cpow ha.le]
  calc
    _ = (a:ℂ) * (a:ℂ)^(s-1) * (t:ℂ)^(s-1) * Real.exp (-(a*t)) := by ring
    _ = _ := by rw [h]

private theorem kernel_scale (hk : 0 < k) (f : ℝ → ℂ) (s : ℂ) (t : ℝ) (hr : 0 < r) :
    gaussKernel k f s t r =
      radial k f s r * ((π*r^2:ℝ) • core s (π*r^2*t)) := by
  have ha : 0 < π*r^2 := by positivity
  rw [core_scale ha,gaussKernel,radial,
    ← radial_power hk hr s,Complex.ofReal_exp,Complex.ofReal_neg]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow]
  rw [show -((π:ℂ)*t)*(r:ℂ)^2 = -(((π:ℂ)*(r:ℂ)^2)*t) by ring]
  ring

private theorem fixed_converges (hk : 0 < k) (f : ℝ → ℂ) (hs : 0 < s.re) (hr : 0 < r) :
    IntegrableOn (fun t => gaussKernel k f s t r) (Ioi 0) := by
  have ha : 0 < π*r^2 := by positivity
  have hi : IntegrableOn (fun t => core s (π*r^2*t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (core s) _ ha,mul_zero]
    exact Complex.GammaIntegral_convergent hs
  simp_rw [kernel_scale hk f s _ hr]
  unfold IntegrableOn at hi
  simp only [Complex.real_smul]
  exact (hi.const_mul ((π*r^2:ℝ):ℂ)).const_mul (radial k f s r)

private theorem fixed_norm (hk : 0 < k) (f : ℝ → ℂ) (s : ℂ) (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), ‖gaussKernel k f s t r‖) =
      ‖radial k f s r‖ * ∫ t in Ioi (0:ℝ), ‖core s t‖ := by
  have ha : 0 < π*r^2 := by positivity
  have h := integral_comp_mul_left_Ioi' (fun u => ‖core s u‖) 0 ha
  rw [mul_zero,smul_eq_mul] at h
  simp only [kernel_scale hk f s _ hr,norm_mul,norm_smul,Real.norm_of_nonneg ha.le]
  rw [integral_const_mul,integral_const_mul,h]

private theorem fixed_integral (hk : 0 < k) (f : ℝ → ℂ) (hs : 0 < s.re) (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), gaussKernel k f s t r) = radial k f s r * Complex.Gamma s := by
  have ha : 0 < π*r^2 := by positivity
  have h := integral_comp_mul_left_Ioi' (core s) 0 ha
  rw [mul_zero] at h
  simp_rw [kernel_scale hk f s _ hr]
  rw [integral_const_mul,integral_smul,h,Complex.Gamma_eq_integral hs]
  rfl

private theorem kernel_measurable (k : ℕ) {f : ℝ → ℂ} (hf : MellinConvergent f 1) (s : ℂ) :
    AEStronglyMeasurable (Function.uncurry (gaussKernel k f s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hi : Integrable f μ := by simpa [MellinConvergent,IntegrableOn,μ] using hf
  have hcp : ContinuousOn (fun t : ℝ => (t:ℂ)^(s-1)) (Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.cpow_const
      (fun _ ht => Complex.ofReal_mem_slitPlane.mpr ht)
  have hp : Continuous (fun x : ℝ × ℝ => (x.2:ℂ)^(2*k-1 : ℕ)) := by fun_prop
  have he : Continuous (fun x : ℝ × ℝ =>
      Complex.exp (-((π:ℂ) * x.1) * (x.2:ℂ)^2)) := by fun_prop
  have h1 : AEStronglyMeasurable (fun x : ℝ × ℝ => (x.1:ℂ)^(s-1)) (μ.prod μ) :=
    (hcp.aestronglyMeasurable measurableSet_Ioi).comp_fst
  have h2 : AEStronglyMeasurable (fun x : ℝ × ℝ => f x.2) (μ.prod μ) :=
    hi.aestronglyMeasurable.comp_snd
  exact h1.mul ((hp.aestronglyMeasurable.mul h2).mul he.aestronglyMeasurable)

theorem gaussKernel_integrable (hk : 0 < k) {f : ℝ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.re → MellinConvergent f w)
    (hs : 0 < s.re) (hs' : s.re < k) :
    Integrable (Function.uncurry (gaussKernel k f s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hpos : 0 < (2*(k:ℂ)-2*s).re := by
    simp
    linarith
  have hrad : IntegrableOn (radial k f s) (Ioi 0) :=
    Integrable.const_mul (hf _ hpos) ((π:ℂ)^(-s))
  rw [integrable_prod_iff' (kernel_measurable k (hf 1 (by simp)) s)]
  constructor
  · filter_upwards [ae_restrict_mem (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)] with r hr
    exact fixed_converges hk f hs hr
  · refine (Integrable.mul_const (Integrable.norm hrad) (∫ t in Ioi (0:ℝ), ‖core s t‖)).congr ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)] with r hr
    exact (fixed_norm hk f s hr).symm

theorem gauss_fubini (hk : 0 < k) {f : ℝ → ℂ}
    (hf : ∀ w : ℂ, 0 < w.re → MellinConvergent f w)
    (hs : 0 < s.re) (hs' : s.re < k) :
    (∫ t in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), gaussKernel k f s t r) =
      (π:ℂ)^(-s) * Complex.Gamma s * mellin f (2*(k:ℂ)-2*s) := by
  rw [integral_integral_swap (gaussKernel_integrable hk hf hs hs')]
  calc
    _ = ∫ r in Ioi (0:ℝ), radial k f s r * Complex.Gamma s := by
      exact setIntegral_congr_fun measurableSet_Ioi fun _ hr => fixed_integral hk f hs hr
    _ = _ := by
      rw [integral_mul_const]
      unfold radial
      rw [integral_const_mul]
      simp only [mellin,smul_eq_mul]
      ring

#print axioms gaussKernel_integrable
#print axioms gauss_fubini

end Sharpness.Mellin
