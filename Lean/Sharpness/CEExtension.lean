import Sharpness.Packing

set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Filter Metric
noncomputable section
namespace Sharpness.Packing

/-- A continuous weighted integral vanishing on a dense family of test
functions vanishes on their entire closed linear span. -/
theorem integral_of_span {d : ℕ} {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ι : Type*} {p : Space d → X} (hp : Continuous p)
    {F : Set (Space d)} (hF : Bornology.IsBounded F)
    {g : Space d → ℂ} (hg : Continuous g) (χ : ι → C(X,ℂ))
    (hd : (Submodule.span ℂ (Set.range χ)).topologicalClosure = ⊤)
    (h : ∀ i, (∫ x in F, g x * χ i (p x)) = 0) (G : C(X,ℂ)) :
    (∫ x in F, g x * G (p x)) = 0 := by
  have hK := hF.isCompact_closure
  have hi (u : C(X,ℂ)) :
      Integrable (fun x => g x * u (p x)) (volume.restrict F) :=
    (ContinuousOn.integrableOn_compact hK
      (hg.mul (u.continuous.comp hp)).continuousOn).mono_set subset_closure
  have hig : Integrable g (volume.restrict F) :=
    (ContinuousOn.integrableOn_compact hK hg.continuousOn).mono_set subset_closure
  let A : C(X,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun u => ∫ x in F, g x * u (p x)
      map_add' := by
        intro u v
        simp only [add_apply, mul_add, integral_add (hi u) (hi v)]
      map_smul' := by
        intro a u
        simp only [smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_left_comm (g _) a, integral_const_mul] }
  have hA (u : C(X,ℂ)) : ‖A u‖ ≤ (∫ x in F, ‖g x‖) * ‖u‖ := by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hig.norm.mul_const ‖u‖) (.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) (norm_nonneg _)
  let B := A.mkContinuous _ hA
  have hspan : Submodule.span ℂ (Set.range χ) ≤ LinearMap.ker B.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have hcl := Submodule.topologicalClosure_minimal _ hspan B.isClosed_ker
  rw [hd] at hcl
  exact hcl (show G ∈ (⊤ : Submodule ℂ C(X,ℂ)) from Submodule.mem_top)

#print axioms integral_of_span

end Sharpness.Packing
