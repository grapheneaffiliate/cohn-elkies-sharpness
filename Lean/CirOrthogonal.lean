import CirDomain

/-! Exact continuous orthogonality over the scaled fundamental interval. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}
variable {G M : ℕ}
open ThetaPhase

theorem wave_deriv (u t : ℝ) : HasDerivAt (fun v => wave (v*t))
    (wave (u*t) * ((t:ℂ) * (2 * π * Complex.I))) u := by
  have h := (((hasDerivAt_id' u).mul_const t).ofReal_comp.mul_const
    (2 * (π:ℂ) * Complex.I)).cexp
  rwa [one_mul] at h

theorem wave_orthogonal (ht : ∃ i : ℤ, R^2 * t = i) (hn : t ≠ 0) :
    (∫ u in domain R, wave (u*t)) = 0 := by
  let D := (t:ℂ) * (2 * π * Complex.I)
  have hd : D ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hn) (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hp : wave (R^2/2*t) = wave (-(R^2/2)*t) := by
    rw [show R^2/2*t = R^2*t + -(R^2/2)*t by ring,wave_add,(wave_one _).mpr ht,one_mul]
  have hc : Continuous (fun u => wave (u*t) * D) :=
    (wave_cont.comp (continuous_id.mul continuous_const)).mul continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => wave_deriv x t) (hc.intervalIntegrable (-(R^2/2)) (R^2/2))
  rw [intervalIntegral.integral_of_le (by nlinarith : -(R^2/2) ≤ R^2/2),
    ← integral_Icc_eq_integral_Ioc,integral_mul_const,hp,sub_self] at he
  exact (mul_eq_zero.mp he).resolve_right hd

theorem wave_integral (ht : ∃ i : ℤ, R^2 * t = i) :
    (∫ u in domain R, wave (u*t)) = if t = 0 then ((R^2:ℝ):ℂ) else 0 := by
  split_ifs with h
  · subst t
    simp only [mul_zero,wave_zero,setIntegral_const,domain_measure,Complex.real_smul,mul_one]
  exact wave_orthogonal ht h

#print axioms wave_deriv
#print axioms wave_orthogonal
#print axioms wave_integral
end Sharpness.Packing.Periodic.Circle
