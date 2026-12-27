import Sharpness.CEGaussian
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic modularity of an even lattice theta series

The two transformations are proved from integrality of the squared
lengths in units of two and the centered Gaussian Poisson formula.
A summable Gaussian dominates the theta series on every horizontal
half-plane of positive height, proving holomorphy and cusp boundedness.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000
open Complex UpperHalfPlane SlashInvariantForm ModularForm
open scoped Real MatrixGroups Manifold
noncomputable section
namespace Sharpness.Packing
open ThetaPhase

variable {d m : ℕ} (L : Submodule ℤ (Space d)) [DiscreteTopology L]

theorem min_theta_term_bound (q : ℝ) (w : ℂ) {a : ℝ} (ha : a ≤ w.im) :
    ‖exp (((q^2 : ℝ) : ℂ) * π * I * w)‖ ≤ Real.exp (-(π * a * q^2)) := by
  rw [norm_exp, Real.exp_le_exp]
  have hm : (((q^2 : ℝ) : ℂ) * π * I * w).re = -(π * w.im * q^2) := by
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hm]
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha Real.pi_pos.le) (sq_nonneg _))

theorem min_theta_summable (z : ℍ) :
    Summable (fun x : L => exp (((‖(x:Space d)‖^2 : ℝ) : ℂ) * π * I * (z:ℂ))) :=
  Summable.of_norm_bounded (gaussian_lattice_real L _ (mul_pos Real.pi_pos z.coe_im_pos))
    (fun x => min_theta_term_bound ‖(x:Space d)‖ z le_rfl)

theorem min_theta_diff (z : ℍ) :
    DifferentiableAt ℂ (theta (fun x : L => ‖(x:Space d)‖^2)) (z:ℂ) := by
  let a := z.im / 2
  let U : Set ℂ := {w | a < w.im}
  let G (x : L) (w : ℂ) := exp (((‖(x:Space d)‖^2 : ℝ) : ℂ) * π * I * w)
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hz : (z:ℂ) ∈ U := half_lt_self z.im_pos
  have h : DifferentiableOn ℂ (fun w => ∑' x : L, G x w) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm (F := G)
      (gaussian_lattice_real L _ (mul_pos Real.pi_pos (half_pos z.im_pos))) _ hu
    · exact fun x w hw => min_theta_term_bound ‖(x:Space d)‖ w (le_of_lt hw)
    · intro x
      unfold G
      fun_prop
  exact h.differentiableAt (hu.mem_nhds hz)

theorem min_theta_bounded :
    IsBoundedAtImInfty (fun z : ℍ => theta (fun x : L => ‖(x:Space d)‖^2) z) := by
  let u (x : L) := Real.exp (-(π * 1 * ‖(x:Space d)‖^2))
  have hu : Summable u := gaussian_lattice_real L _ (mul_pos Real.pi_pos one_pos)
  refine isBoundedAtImInfty_iff.mpr ⟨∑' x : L, u x, 1, ?_⟩
  intro z hz
  exact (norm_tsum_le_tsum_norm (min_theta_summable L z).norm).trans
    ((min_theta_summable L z).norm.tsum_le_tsum (fun x => min_theta_term_bound ‖(x:Space d)‖ z hz) hu)

#print axioms min_theta_summable
#print axioms min_theta_diff
#print axioms min_theta_bounded

omit [DiscreteTopology L] in
theorem min_theta_inversion (hd : d = 8*m)
    (hP : GaussianPoisson ((↑) : L → Space d)) (z : ℂ) (hz : 0 < z.im) :
    theta (fun x : L => ‖(x:Space d)‖^2) (-1 / z) =
      z^(4*m) * theta (fun x : L => ‖(x:Space d)‖^2) z := by
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  let b : ℂ := π * I / z
  have hb : 0 < b.re := by
    simp only [b, div_re, mul_re, mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im,
      mul_zero, mul_one, zero_mul, sub_zero, zero_div, zero_add, add_zero]
    exact div_pos (mul_pos Real.pi_pos hz) (normSq_pos.mpr hz')
  have hk : (π : ℂ) / b = -I * z := by
    rw [div_eq_iff (show b ≠ 0 from fun h => by simp [h] at hb)]
    dsimp [b]
    field_simp
    ring_nf
    simp [I_sq]
  have hk' : ((π : ℂ) / b)^((Module.finrank ℝ (Space d) : ℂ)/2) = z^(4*m) := by
    have he : (Module.finrank ℝ (Space d) : ℂ)/2 = ((4*m:ℕ) : ℂ) := by
      rw [show Module.finrank ℝ (Space d) = 8*m by simpa [Space] using hd]
      push_cast
      ring
    have hI : (-I)^4 = 1 := by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, neg_sq, I_sq]
      norm_num
    rw [hk, he, cpow_natCast, mul_pow, pow_mul (-I), hI, one_pow, one_mul]
  calc
    _ = ∑' i : L, gaussian b (i:Space d) := by
      apply tsum_congr
      intro i
      unfold gaussian
      rw [ofReal_pow]
      congr 1
      dsimp [b]
      ring
    _ = _ := (hP _ hb).tsum_eq
    _ = _ := by
      unfold theta
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      unfold gaussian
      rw [fourier_gaussian_innerProductSpace hb, hk', ofReal_pow]
      congr 2
      calc
        _ = -((π : ℂ) / b) * π * ‖(i:Space d)‖ ^ 2 := by ring
        _ = _ := by rw [hk]; ring

#print axioms min_theta_inversion

theorem min_theta_modular (hd : d = 8*m)
    (he : ∀ x ∈ L, ∃ n : ℕ, ‖x‖^2 = 2*n)
    (hP : GaussianPoisson ((↑) : L → Space d)) :
    ∃ F : ModularForm 𝒮ℒ ((4*m:ℕ):ℤ),
      ∀ z : ℍ, F z = theta (fun x : L => ‖(x:Space d)‖^2) z := by
  let f := fun z : ℍ => theta (fun x : L => ‖(x:Space d)‖^2) z
  let k := ((4*m:ℕ):ℤ)
  have hs : (f ∣[k] ModularGroup.S) = f := by
    funext z
    rw [slash_S_apply]
    change theta _ (-(z:ℂ))⁻¹ * (z:ℂ)^(-k) = theta _ z
    rw [show (-(z:ℂ))⁻¹ = -1 / (z:ℂ) by simp [neg_div], min_theta_inversion L hd hP z z.coe_im_pos]
    unfold k
    rw [zpow_neg, zpow_natCast]
    field_simp [z.ne_zero]
  have ht : (f ∣[k] ModularGroup.T) = f := by
    funext z
    rw [SL_slash_apply, denom, modular_T_smul]
    have hh := theta_period (fun x : L => ‖(x:Space d)‖^2)
      (fun x => he x x.property) z
    simpa [f, coe_vadd, add_comm] using hh
  have hi := slash_action_generators_SL2Z hs ht
  let F : ModularForm 𝒮ℒ k := {
    toFun := f
    slash_action_eq' := by
      rintro _ ⟨A,rfl⟩
      exact hi A
    holo' := fun z => (min_theta_diff L z).mdifferentiableAt.comp z z.mdifferentiable_coe
    bdd_at_cusps' := by
      intro c hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro γ _
      rw [hi γ]
      exact min_theta_bounded L
  }
  exact ⟨F,fun _ => rfl⟩

#print axioms min_theta_modular

end Sharpness.Packing
