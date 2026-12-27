import CirProfile
import CirPoisson

/-! Separating the universal profile from the Gaussian Fourier transform. -/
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

def width (R β : ℝ) (q : ℕ) := ((q:ℝ)/R) * ‖Z (R^2*β)‖

theorem width_pos (hR : 0 < R) (β : ℝ) (q : ℕ) [NeZero q] :
    0 < width R β q := mul_pos (div_pos (by exact_mod_cast NeZero.pos q) hR)
      (norm_pos_iff.mpr (Z_ne _))

theorem fourier_gauss {b : ℂ} (hb : 0 < b.re) (ξ : Space d) :
    𝓕 (gaussian b : Space d → ℂ) ξ =
      ((π:ℂ)/b)^((nu d:ℝ):ℂ) * gaussian ((π:ℂ)^2/b) ξ := by
  unfold gaussian
  rw [fourier_gaussian_innerProductSpace hb,finrank_euclideanSpace_fin,nu]
  push_cast
  congr 2
  ring

variable [NeZero q]

theorem factor_eval (d : ℕ) (ha : 0 < a) (hR : 0 < R) (β : ℝ) :
    ((π:ℂ)/param a R β q)^((nu d:ℝ):ℂ) =
      (↑(factor d a * (R/q)^d : ℝ) : ℂ) * kernel d (R^2*β) := by
  have hq := NeZero.pos q
  have he : (π:ℂ)/param a R β q =
      (↑(2 * π / a * (R/q)^2 : ℝ) : ℂ) * (Z (R^2*β))⁻¹ := by
    rw [param]
    push_cast
    have hn := Z_ne (R^2*β)
    have h₁ := Complex.ofReal_ne_zero.mpr ha.ne'
    have h₂ := Complex.ofReal_ne_zero.mpr hR.ne'
    have h₃ : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  rw [he,Complex.ofReal_mul_cpow (by positivity),← Complex.ofReal_cpow (by positivity),
    Real.mul_rpow (by positivity) (by positivity),twice_rpow d (by positivity)]
  rfl

theorem inv_re (ha : 0 < a) (hR : 0 < R) (β : ℝ) :
    (((π:ℂ)^2)/param a R β q).re = (2*π^2/a) / (width R β q)^2 := by
  have hq := NeZero.pos q
  have hz := norm_pos_iff.mpr (Z_ne (R^2*β))
  rw [← Complex.ofReal_pow,Complex.div_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    zero_div,add_zero,Complex.normSq_eq_norm_sq,param_re,param,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < a/2*((q:ℝ)/R)^2),width]
  field_simp

theorem ft_param (ha : 0 < a) (hR : 0 < R) (β : ℝ) (ξ : Space d) :
    𝓕 (gaussian (param a R β q) : Space d → ℂ) ξ =
      (↑(factor d a * (R/q)^d : ℝ) : ℂ) * kernel d (R^2*β) *
        gaussian ((π:ℂ)^2/param a R β q) ξ := by
  rw [fourier_gauss (param_pos ha hR _ _),factor_eval _ ha hR]

#print axioms fourier_gauss
#print axioms factor_eval
#print axioms inv_re
#print axioms ft_param
end Sharpness.Packing.Periodic.Circle
