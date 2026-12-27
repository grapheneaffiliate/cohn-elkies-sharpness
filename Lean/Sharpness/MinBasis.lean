import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-! Level-one forms of weight 4m in the Eisenstein–discriminant basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Sharpness.JetRank
open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups

local notation "A" => qExpansion 1 E₄
local notation "D" => qExpansion 1 discriminant

private noncomputable def V (m : ℕ) : Submodule ℂ (PowerSeries ℂ) :=
  Submodule.span ℂ (Set.range (fun i : Fin (m/3+1) => A^(m-3*i.val)*D^i.val))

private theorem pure_mem (m : ℕ) : A^m ∈ V m := by
  apply Submodule.subset_span
  refine ⟨⟨0, by omega⟩, ?_⟩
  simp

private theorem shift_mem {m : ℕ} (hm : 3 ≤ m) {G : PowerSeries ℂ}
    (hG : G ∈ V (m-3)) : D * G ∈ V m := by
  unfold V at hG
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨⟨i.val+1,by omega⟩,?_⟩
    dsimp only
    rw [show m - 3 * (i.val+1) = m - 3 - 3*i.val by omega, pow_succ]
    ring
  | zero => rw [mul_zero]; exact (V m).zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact (V m).add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact (V m).smul_mem a hx

private theorem pure_coeff (m : ℕ) : (A^m).coeff 0 = 1 := by
  have h : (A).coeff 0 = 1 := E_qExpansion_coeff_zero (k := 4) (by decide) ⟨2,rfl⟩
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h ⊢
  rw [map_pow, h, one_pow]

private theorem residual (m : ℕ) (F : ModularForm 𝒮ℒ ((4*m : ℕ):ℤ)) :
    ∃ G : ModularForm 𝒮ℒ (((4*m : ℕ):ℤ)-12),
      qExpansion 1 F = D * qExpansion 1 G + (qExpansion 1 F).coeff 0 • A^m := by
  let H : ModularForm 𝒮ℒ ((4*m : ℕ):ℤ) :=
    (E₄.pow m).mcast (by push_cast; ring)
  let c := (qExpansion 1 F).coeff 0
  let R := F - c • H
  have hr : qExpansion 1 R = qExpansion 1 F - c • A^m := by
    unfold R
    rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    exact congrArg (fun x => qExpansion 1 F - c • x)
      (ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL E₄ m)
  have hz : (qExpansion 1 R).coeff 0 = 0 := by
    rw [hr, map_sub, PowerSeries.coeff_smul, pure_coeff, smul_eq_mul, mul_one]
    exact sub_self _
  refine ⟨CuspForm.discriminantEquiv (R.toCuspForm hz),?_⟩
  rw [← qExpansion_eq_qExpansion_discriminant_mul R hz, hr, sub_add_cancel]

/-- Every weight-4m level-one form is a linear combination of
E₄^(m-3i) Δ^i for 0 ≤ i ≤ ⌊m/3⌋, with equality at every coefficient. -/
theorem minBasis_span (m : ℕ) (F : ModularForm 𝒮ℒ ((4*m : ℕ):ℤ)) :
    qExpansion 1 F ∈ Submodule.span ℂ (Set.range
      (fun i : Fin (m/3+1) => (qExpansion 1 E₄)^(m-3*i.val)*
        (qExpansion 1 discriminant)^i.val)) := by
  change qExpansion 1 F ∈ V m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨G,hG⟩ := residual m F
    rw [hG]
    refine (V m).add_mem ?_ ((V m).smul_mem _ (pure_mem m))
    rcases lt_or_ge m 3 with hm|hm
    · have hz : G = 0 := rank_zero_iff_forall_zero.mp
        (levelOne_neg_weight_rank_zero (by omega)) G
      rw [hz, FunLike.coe_zero, qExpansion_zero, mul_zero]
      exact (V m).zero_mem
    · have he : ((4*m : ℕ):ℤ)-12 = ((4*(m-3) : ℕ):ℤ) := by omega
      exact shift_mem hm (ih (m-3) (by omega) (G.mcast he))

#print axioms minBasis_span

end Sharpness.JetRank
