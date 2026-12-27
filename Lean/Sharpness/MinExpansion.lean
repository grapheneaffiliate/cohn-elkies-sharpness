import Sharpness.CEGaussian
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Theta coefficients are exact shell counts

Absolute summability permits grouping the theta series by the integer
half squared norm. Uniqueness of the expansion at the cusp then identifies
every coefficient, including the constant term and any initial gap.
-/

set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
open UpperHalfPlane Complex ModularForm
open scoped MatrixGroups Real

variable {d : ℕ} {k : ℤ} (L : Submodule ℤ (Space d)) [DiscreteTopology L]

def thetaShell (n : ℕ) : Set L := {x : L | ‖(x : Space d)‖^2 = 2*n}

theorem theta_shell_finite (n : ℕ) : (thetaShell L n).Finite := by
  rw [← Set.finite_coe_iff]
  by_contra h
  have : Infinite (thetaShell L n) := ⟨h⟩
  have hs : Summable (fun _ : thetaShell L n => Real.exp (-(2*(n:ℝ)))) := by
    refine ((gaussian_lattice_real L 1 one_pos).subtype (fun x => x ∈ thetaShell L n)).congr ?_
    intro x
    rw [Function.comp_apply,one_mul,show ‖((x : L) : Space d)‖^2 = 2*n from x.property]
  exact (Real.exp_ne_zero _) ((summable_const_iff _).mp hs)

private theorem theta_hasSum (z : ℍ) :
    HasSum (fun x : L => Complex.exp (((‖(x : Space d)‖^2 : ℝ) : ℂ) * π * I * (z : ℂ)))
      (ThetaPhase.theta (fun x : L => ‖(x : Space d)‖^2) z) := by
  have hp : 0 < (-(π * (I * (z : ℂ)))).re := by
    rw [neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,I_mul_re,
      UpperHalfPlane.coe_im,mul_neg,neg_neg]
    exact mul_pos Real.pi_pos z.im_pos
  apply Summable.hasSum
  refine (gaussian_summable L _ hp).congr ?_
  intro x
  unfold ThetaPhase.gaussian
  rw [Complex.ofReal_pow]
  congr 1
  ring

variable (he : ∀ x ∈ L, ∃ n : ℕ, ‖x‖^2 = 2*n)
    (F : ModularForm 𝒮ℒ k)
    (hf : ∀ z : ℍ, F z = ThetaPhase.theta (fun x : L => ‖(x : Space d)‖^2) z)
include he hf

theorem theta_coeff_shell (n : ℕ) :
    (qExpansion 1 F).coeff n = (Nat.card (thetaShell L n) : ℂ) := by
  choose m hm using fun x : L => he x x.property
  refine (ModularFormClass.qExpansion_coeff_unique (c := fun j => (Nat.card (thetaShell L j) : ℂ))
    (f := F) one_pos one_mem_strictPeriods_SL ?_ n).symm
  intro z
  rw [hf]
  refine ((theta_hasSum L z).tsum_fiberwise m).congr_fun ?_
  intro j
  have hfiber : m ⁻¹' {j} = thetaShell L j := by
    ext x
    change m x = j ↔ ‖(x : Space d)‖^2 = 2*j
    rw [hm x]
    simp
  rw [hfiber]
  let _ := (theta_shell_finite L j).fintype
  have hterm (x : thetaShell L j) :
      Complex.exp (((‖((x : L) : Space d)‖^2 : ℝ) : ℂ) * π * I * (z : ℂ)) =
        Function.Periodic.qParam 1 (z : ℂ) ^ j := by
    rw [show ‖((x : L) : Space d)‖^2 = 2*j from x.property,Function.Periodic.qParam,
      ← Complex.exp_natCast_mul]
    push_cast
    congr 1
    ring
  simp only [hterm,tsum_fintype,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,
    nsmul_eq_mul,smul_eq_mul]

theorem theta_coeff_zero : (qExpansion 1 F).coeff 0 = 1 := by
  have hz : thetaShell L 0 = {0} := by
    ext x
    simp [thetaShell]
  rw [theta_coeff_shell L he F hf,hz]
  simp

theorem theta_coeff_gap {s : ℕ}
    (hmin : ∀ x ∈ L, x ≠ 0 → 2*(s:ℝ) < ‖x‖^2) {n : ℕ}
    (hn : 0 < n) (hns : n ≤ s) :
    (qExpansion 1 F).coeff n = 0 := by
  have hnil : thetaShell L n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    change ‖(x : Space d)‖^2 = 2*n at hx
    have hne : (x : Space d) ≠ 0 := by
      intro hzero
      have hpos : (0 : ℝ) < 2*n := by positivity
      rw [hzero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hx
      exact hpos.ne hx
    have hle : (n : ℝ) ≤ s := by exact_mod_cast hns
    linarith only [hmin x x.property hne, hx, hle]
  rw [theta_coeff_shell L he F hf,hnil]
  simp

#print axioms theta_shell_finite
#print axioms theta_coeff_shell
#print axioms theta_coeff_zero
#print axioms theta_coeff_gap

end Sharpness.Packing
