import CirTheta

/-! The universal archimedean profile and its elementary bounds. -/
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

def nu (d : ℕ) : ℝ := (d:ℝ)/2

def kernel (d : ℕ) (u : ℝ) := (Z u)⁻¹ ^ ((nu d : ℝ):ℂ)

def factor (d : ℕ) (a : ℝ) := (2*π/a) ^ nu d

theorem factor_pos (d : ℕ) (ha : 0 < a) : 0 < factor d a := by unfold factor;positivity

theorem nu_pos (hd : 0 < d) : 0 < nu d := by unfold nu;positivity

theorem nu_gt (hd : 5 ≤ d) : 2 < nu d := by unfold nu;rw [lt_div_iff₀ (by norm_num)];norm_cast

theorem nu_mul (d : ℕ) : 2*nu d = (d:ℝ) := by unfold nu;ring

theorem rpow_twice (d : ℕ) (ht : 0 ≤ t) : (t^nu d)^2 = t^d := by
  rw [← Real.rpow_mul_natCast ht,mul_comm]
  norm_num only [Nat.cast_ofNat,nu_mul,Real.rpow_natCast]

theorem twice_rpow (d : ℕ) (ht : 0 ≤ t) : (t^2)^nu d = t^d := by
  rw [← Real.rpow_natCast_mul ht]
  norm_num only [Nat.cast_ofNat,nu_mul,Real.rpow_natCast]

theorem kernel_norm (d : ℕ) (u : ℝ) : ‖kernel d u‖ = ‖Z u‖ ^ (-nu d) := by
  rw [kernel,Complex.norm_cpow_real,norm_inv,Real.inv_rpow (norm_nonneg _),
    Real.rpow_neg (norm_nonneg _)]

theorem Z_lower (u : ℝ) : 1 ≤ ‖Z u‖ := by simpa only [Z_re] using Complex.re_le_norm (Z u)

theorem Z_linear (u : ℝ) : |u| ≤ ‖Z u‖ := by
  have hi : (Z u).im = -(2*π*u) := by simp [Z]
  have he := Complex.abs_im_le_norm (Z u)
  rw [hi,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at he
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])) he

theorem Z_upper (u : ℝ) : ‖Z u‖ ≤ 1+2*π*|u| := by
  refine (norm_sub_le 1 _).trans ?_
  simp only [norm_mul,norm_one,Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,le_refl]

theorem kernel_cont (d : ℕ) : Continuous (kernel d) := by
  have hz : Continuous (fun u : ℝ => (Z u)⁻¹) := by
    exact (show Continuous Z by unfold Z;fun_prop).inv₀ Z_ne
  unfold kernel
  refine hz.cpow continuous_const ?_
  intro u
  exact Or.inl (by
    rw [Complex.inv_re,Z_re]
    exact div_pos one_pos (Complex.normSq_pos.mpr (Z_ne _)))

#print axioms rpow_twice
#print axioms kernel_norm
#print axioms kernel_cont
end Sharpness.Packing.Periodic.Circle
