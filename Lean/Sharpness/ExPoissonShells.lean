import Sharpness.ExPoissonZeros
import Sharpness.MinExpansion

/-!
# Grouping lattice Poisson summation into squared-radius shells

The weights are shell multiplicities. The summation identity also
holds after every positive dilation of a radial Schwartz function.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
open MeasureTheory Function
open scoped FourierTransform SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass

variable {d : ℕ} {r : ℝ} (L : Submodule ℤ (Space d)) [DiscreteTopology L]

def shellCoeff (M : Submodule ℤ (Space d)) (n : ℕ) : ℝ :=
  (Nat.card (thetaShell M n) : ℝ)

def shellVector (e : Space d) (n : ℕ) := Real.sqrt (2*n) • e

def squareProfile (f : 𝓢(Space d, ℂ)) (e : Space d) (x : ℝ) : ℝ :=
  (f (Real.sqrt x • e)).re

omit [DiscreteTopology L] in
theorem shellCoeff_zero : shellCoeff L 0 = 1 := by
  have hz : thetaShell L 0 = {0} := by ext x; simp [thetaShell]
  simp [shellCoeff,hz]

theorem shellCoeff_pos_iff (n : ℕ) :
    0 < shellCoeff L n ↔ (thetaShell L n).Nonempty := by
  let _ := (theta_shell_finite L n).fintype
  rw [shellCoeff,Nat.card_eq_fintype_card,Nat.cast_pos,Fintype.card_pos_iff,Set.nonempty_coe_sort]

theorem shellVector_norm {e : Space d} (he : ‖e‖ = 1) (n : ℕ) :
    ‖shellVector e n‖ = Real.sqrt (2*n) := by
  rw [shellVector,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),he,mul_one]

theorem shellVector_norm_eq {e : Space d} (he : ‖e‖ = 1) {x : Space d} {n : ℕ}
    (hx : ‖x‖^2 = 2*n) : ‖x‖ = ‖shellVector e n‖ := by
  rw [shellVector_norm he,← hx,Real.sqrt_sq (norm_nonneg _)]

variable [IsZLattice ℝ L] {e : Space d}

theorem shell_poisson (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (he : ∀ x ∈ L, ∃ n : ℕ, ‖x‖^2 = 2*n) (hu : ‖e‖ = 1)
    (f : 𝓢(Space d, ℂ)) (hf : IsRadial (f : Space d → ℂ)) :
    HasSum (fun n => shellCoeff L n *
      ((f (shellVector e n)).re - (𝓕 f (shellVector e n)).re)) 0 := by
  choose m hm using fun x : L => he x x.property
  refine ((schwartz_poisson_re L hi hv f).tsum_fiberwise m).congr_fun ?_
  have hh : IsRadial ((𝓕 f : 𝓢(Space d, ℂ)) : Space d → ℂ) := by
    rw [SchwartzMap.fourier_coe]
    exact radial_fourier hf
  intro n
  have hfiber : m ⁻¹' {n} = thetaShell L n := by
    ext x
    change m x = n ↔ ‖(x : Space d)‖^2 = 2*n
    rw [hm x]
    simp
  rw [hfiber]
  let _ := (theta_shell_finite L n).fintype
  have hterm (x : thetaShell L n) :
      (f ((x:L):Space d)).re - (𝓕 f ((x:L):Space d)).re =
      (f (shellVector e n)).re - (𝓕 f (shellVector e n)).re := by
    have hnorm := shellVector_norm_eq hu (x := ((x:L):Space d)) (n := n) x.property
    rw [hf hnorm,hh hnorm]
  simp only [hterm, shellCoeff, tsum_fintype,Finset.sum_const,Finset.card_univ,
    Nat.card_eq_fintype_card,nsmul_eq_mul]

theorem shell_positive_formula (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (he : ∀ x ∈ L, ∃ n : ℕ, ‖x‖^2 = 2*n) (hu : ‖e‖ = 1)
    (hs : Separated r (L : Set (Space d))) :
    PositiveFormula r (shellCoeff L) (shellVector e) := by
  refine ⟨by simp [shellVector],shellCoeff_zero L,fun i => Nat.cast_nonneg _,?_,
    shell_poisson L hi hv he hu⟩
  intro i hi ha
  have hp : 0 < shellCoeff L i := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm ha)
  obtain ⟨x,hx⟩ := (shellCoeff_pos_iff L i).mp hp
  have hn : (x:Space d) ≠ 0 := by
    intro hz
    change ‖(x:Space d)‖^2 = 2*i at hx
    simp [hz,hi] at hx
  rw [← shellVector_norm_eq hu (x := (x:Space d)) hx]
  simpa using hs x.property L.zero_mem hn

theorem shell_dilation (hi : IntegralHull L) (hv : ZLattice.covolume L volume = 1)
    (he : ∀ x ∈ L, ∃ n : ℕ, ‖x‖^2 = 2*n) (hu : ‖e‖ = 1)
    (f : 𝓢(Space d, ℂ)) (hf : IsRadial (f : Space d → ℂ)) {u : ℝ} (hp : 0 < u) :
    HasSum (Dilation.term d (shellCoeff L) (squareProfile f e) (squareProfile (𝓕 f) e) u) 0 := by
  let g : 𝓢(Space d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scale hp) f
  have hg (x : Space d) : g x = f (u • x) := rfl
  have hg' : IsRadial (g : Space d → ℂ) := by
    intro x y hxy
    rw [hg,hg]
    apply hf
    change ‖x‖ = ‖y‖ at hxy
    change ‖u • x‖ = ‖u • y‖
    rw [norm_smul,norm_smul,hxy]
  have hh (x : Space d) : 𝓕 g x = (u^d)⁻¹ • 𝓕 f (u⁻¹ • x) := by
    have h := rescale f hp x
    rw [show Module.finrank ℝ (Space d) = d by simp [Space]] at h
    exact h
  refine (shell_poisson L hi hv he hu g hg').congr_fun ?_
  intro n
  rw [Dilation.term, hg, hh, Complex.smul_re, smul_eq_mul]
  unfold squareProfile shellVector
  rw [smul_smul,smul_smul,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_div (by positivity),Real.sqrt_sq hp.le,div_eq_inv_mul]

#print axioms shell_poisson
#print axioms shell_positive_formula
#print axioms shell_dilation
end Sharpness.Packing
