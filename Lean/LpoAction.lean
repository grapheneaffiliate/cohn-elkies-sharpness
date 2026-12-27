import LpoHaar

/-! The orthogonal action gives rotation invariant integrals. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

theorem joint_act : Continuous (fun q : Rot d × Space d => act q.1 q.2) := by
  change Continuous (fun q : Rot d × Space d => (↑(q.1⁻¹) : Space d →L[ℝ] Space d) q.2)
  have h : Continuous (fun q : Rot d × Space d => (↑(q.1⁻¹) : Space d →L[ℝ] Space d)) :=
    continuous_subtypeVal.comp continuous_fst.inv
  exact h.clm_apply continuous_snd

theorem act_mul (g h : Rot d) (x : Space d) :
    act (g*h) x = act h (act g x) := by
  unfold act
  rw [mul_inv_rev,map_mul]
  rfl

theorem acts {x y : Space d} (h : ‖x‖ = ‖y‖) :
    ∃ g : Rot d, act g x = y := by
  let e := (ℝ ∙ (x-y))ᗮ.reflection
  refine ⟨(Unitary.linearIsometryEquiv.symm e)⁻¹, ?_⟩
  rw [act, inv_inv, MulEquiv.apply_symm_apply]
  exact Submodule.reflection_sub h

def radialMean (f : Space d → ℂ) (x : Space d) : ℂ := ∫ g, f (act g x) ∂uniform d


theorem radial_mean (f : Space d → ℂ) : IsRadial (radialMean f) := by
  intro x y h
  obtain ⟨g,rfl⟩ := acts h
  have e := (integral_mul_left_eq_self (μ:=uniform d) (fun a => f (act a x)) g).symm
  simp only [act_mul] at e
  exact e

#print axioms joint_act
#print axioms act_mul
#print axioms acts
#print axioms radial_mean

end Sharpness.Packing.Extension
