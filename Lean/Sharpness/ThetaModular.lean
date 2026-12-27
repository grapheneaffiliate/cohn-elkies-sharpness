import Sharpness.ThetaEval
import Mathlib.NumberTheory.ModularForms.QExpansion

/-! The modularity test uses only a convergent even expansion and the
transformation under inversion. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
open UpperHalfPlane SlashInvariantForm ModularForm
open scoped Real MatrixGroups Manifold
noncomputable section
namespace Sharpness.Packing.Asym

def nome (z : ℂ) := Complex.exp (π * Complex.I * z)
variable {X : PowerSeries ℝ} {f : ℂ → ℂ} {k : ℕ}

theorem norm_nome (z : ℂ) : ‖nome z‖ = Real.exp (-π*z.im) := by
  simp [nome,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

def Expansion (X : PowerSeries ℝ) (f : ℂ → ℂ) :=
  ∀ z : ℂ, 0 < z.im → Evaluates X (nome z) (f z)

theorem Expansion.diff (hx : Expansion X f) (z : ℍ) : DifferentiableAt ℂ f z := by
  let g := fun (j : ℕ) (w : ℂ) => (X.coeff j : ℂ)*nome w ^ j
  let U := {w : ℂ | z.im/2 < w.im}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let p : ℂ := (z.im/2:ℝ) * Complex.I
  have hp : p.im = z.im/2 := by simp [p]
  have hs : Summable (fun j => ‖g j p‖) :=
    (hx p (by rw [hp];exact half_pos z.im_pos)).summable.norm
  have hu' : DifferentiableOn ℂ (fun w => ∑' j, g j w) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm (F:=g) hs _ hu
    · intro j w hw
      dsimp only [g]
      rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_nome,norm_nome,hp]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hw)
          (neg_nonpos.mpr Real.pi_pos.le))) _) (norm_nonneg _)
    · intro j w _
      unfold g nome
      fun_prop
  have hEq : Set.EqOn f (fun w => ∑' j, g j w) U := by
    intro w hw
    exact (hx w ((half_pos z.im_pos).trans hw)).tsum_eq.symm
  exact (hu'.congr hEq).differentiableAt (hu.mem_nhds (half_lt_self z.im_pos))

theorem Expansion.bounded (hx : Expansion X f) :
    IsBoundedAtImInfty (fun z : ℍ => f z) := by
  refine isBoundedAtImInfty_of_hasSum_qExpansion (h:=2)
    (c := fun i => (X.coeff i:ℂ)) (by norm_num) ?_
  intro z
  have hq : Function.Periodic.qParam 2 z = nome z := by
    rw [Function.Periodic.qParam,nome]
    push_cast
    congr 1
    ring
  rw [hq]
  exact hx _ z.im_pos

theorem Expansion.period (hx : Expansion X f) (ho : ∀ n, X.coeff (2*n+1) = 0)
    (z : ℂ) (hz : 0 < z.im) : f (z+1) = f z := by
  have hq : nome (z+1) = -nome z := by
    rw [nome,nome,mul_add,mul_one,Complex.exp_add,Complex.exp_pi_mul_I]
    ring
  have hs := hx (z+1) (by simpa using hz)
  rw [hq] at hs
  apply (HasSum.unique hs)
  refine (hx z hz).congr_fun ?_
  intro j
  rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with hj|hj
  · rw [hj,pow_mul,pow_mul,neg_sq]
  · rw [hj,ho,Complex.ofReal_zero,zero_mul,zero_mul]

theorem Expansion.modular (hx : Expansion X f) (ho : ∀ n, X.coeff (2*n+1) = 0)
    (hi : ∀ z : ℂ, 0 < z.im → f (-1/z) = z^k * f z) :
    ∃ F : ModularForm 𝒮ℒ (k:ℤ), ∀ z : ℍ, F z = f z := by
  let g := fun z : ℍ => f z
  have hs : (g ∣[(k:ℤ)] ModularGroup.S) = g := by
    funext z
    rw [slash_S_apply]
    change f (-(z:ℂ))⁻¹ * (z:ℂ)^(-(k:ℤ)) = f z
    rw [show (-(z:ℂ))⁻¹ = -1 / (z:ℂ) by simp [neg_div],hi z z.coe_im_pos,
      zpow_neg,zpow_natCast]
    field_simp [z.ne_zero]
  have ht : (g ∣[(k:ℤ)] ModularGroup.T) = g := by
    funext z
    rw [SL_slash_apply,denom,modular_T_smul]
    simpa [g,coe_vadd,add_comm] using hx.period ho z z.coe_im_pos
  have ha := slash_action_generators_SL2Z hs ht
  let F : ModularForm 𝒮ℒ (k:ℤ) := {
    toFun := g
    slash_action_eq' := by
      rintro _ ⟨A,rfl⟩
      exact ha A
    holo' := fun z => (hx.diff z).mdifferentiableAt.comp z z.mdifferentiable_coe
    bdd_at_cusps' := by
      intro c hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro γ _
      rw [ha γ]
      exact hx.bounded
  }
  exact ⟨F,fun _ => rfl⟩

#print axioms norm_nome
#print axioms Expansion.diff
#print axioms Expansion.bounded
#print axioms Expansion.period
#print axioms Expansion.modular
end Sharpness.Packing.Asym
