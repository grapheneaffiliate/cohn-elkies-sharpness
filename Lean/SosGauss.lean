import Sharpness.CEProof
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
open scoped Real SchwartzMap FourierTransform RealInnerProductSpace
open MeasureTheory Function

/-! Schwartz regularity of a Gaussian times any smooth function of temperate growth. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Sharpness.Packing.CdLS
variable {d : ℕ}

def rad (x : Space d) : ℝ := π*‖x‖^2

theorem rad_temperate : HasTemperateGrowth (rad : Space d → ℝ) :=
  (show HasTemperateGrowth (fun _ : Space d => π) by fun_prop).mul (hasTemperateGrowth_norm_sq _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem temperate_diff {g : Space d → E} (hg : HasTemperateGrowth g) :
    HasTemperateGrowth (fderiv ℝ g) := by
  refine ⟨hg.1.fderiv_right (by simp),fun n => ?_⟩
  obtain ⟨k,C,h⟩ := hg.2 (n+1)
  exact ⟨k,C,fun x => by rw [norm_iteratedFDeriv_fderiv];exact h x⟩

theorem exp_bound (m : ℕ) (x : Space d) :
    (1+‖x‖)^m * Real.exp (-rad x) ≤ Real.exp ((m:ℝ)^2) := by
  have h : 1 + ‖x‖ ≤ Real.exp ‖x‖ := by rw [add_comm];exact Real.add_one_le_exp _
  calc
    _ ≤ (Real.exp ‖x‖)^m * Real.exp (-rad x) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp,rad]
      have hp : (1:ℝ) ≤ π := by linarith [Real.pi_gt_three]
      nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖x‖),
        sq_nonneg ((m:ℝ) - ‖x‖),sq_nonneg (m:ℝ),sq_nonneg ‖x‖]

theorem gauss_deriv (g : Space d → E) (hg : HasTemperateGrowth g) :
    ∃ h : Space d → Space d →L[ℝ] E, HasTemperateGrowth h ∧
      fderiv ℝ (fun x => Real.exp (-rad x) • g x) =
        (fun x => Real.exp (-rad x) • h x) := by
  let f : Space d → ℝ := fun x => -rad x
  have hf : HasTemperateGrowth f := rad_temperate.neg
  let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Space d) E
  refine ⟨fun x => fderiv ℝ g x + L (fderiv ℝ f x) (g x),
    (temperate_diff hg).add (L.bilinear_hasTemperateGrowth (temperate_diff hf) hg),?_⟩
  funext x
  have h := ((hf.1.differentiable (by simp) x).hasFDerivAt.exp.smul
    (hg.1.differentiable (by simp) x).hasFDerivAt).fderiv
  refine h.trans ?_
  ext1 y
  simp [L,f,smul_add,mul_smul]

theorem rapid (k n : ℕ) (g : Space d → E) (hg : HasTemperateGrowth g) :
    ∃ C : ℝ, ∀ x : Space d,
       ‖x‖^k * ‖iteratedFDeriv ℝ n (fun z => Real.exp (-rad z) • g z) x‖ ≤ C := by
  induction n generalizing E with
  | zero =>
    obtain ⟨m,C,hC,h⟩ := hg.norm_iteratedFDeriv_le_uniform 0
    refine ⟨C * Real.exp (((k+m:ℕ):ℝ)^2),fun x => ?_⟩
    have hu := h 0 le_rfl x
    rw [norm_iteratedFDeriv_zero] at hu
    rw [norm_iteratedFDeriv_zero,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ (1+‖x‖)^k * (Real.exp (-rad x) * (C*(1+‖x‖)^m)) := by
        gcongr
        · linarith
      _ = C * ((1+‖x‖)^(k+m)*Real.exp (-rad x)) := by rw [pow_add];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_bound _ _) hC
  | succ n ih =>
    obtain ⟨h,hg,he⟩ := gauss_deriv g hg
    obtain ⟨C,hC⟩ := ih h hg
    refine ⟨C,fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,he]
    exact hC x

def gaussianTimes (g : Space d → ℂ) (hg : HasTemperateGrowth g) : 𝓢(Space d, ℂ) where
  toFun x := Real.exp (-rad x) • g x
  smooth' := (rad_temperate.1.neg.exp).smul hg.1
  decay' k n := rapid k n g hg

#print axioms gauss_deriv
#print axioms rapid
#print axioms gaussianTimes
end Sharpness.Packing.CdLS
