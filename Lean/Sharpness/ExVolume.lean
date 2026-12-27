import Sharpness.ExVolumeIndex

/-!
# Unit covolume of the normalized Leech construction

Compare with the image of the full integer coordinate group under
scaling by the reciprocal square root of eight.
-/
open MeasureTheory Module ZSpan
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Sharpness.Packing.Leech

variable {C : AddSubgroup Word}

private def std := EuclideanSpace.basisFun (Fin 24) ℝ

private def scale : ℝˣ := Units.mk0 (Real.sqrt 8)⁻¹ (by positivity)

private def basis : Basis (Fin 24) ℝ (Space 24) :=
  std.toBasis.unitsSMul (fun _ => scale)

private abbrev ambient := Submodule.span ℤ (Set.range basis)

private theorem embed_single (i : Fin 24) (n : ℤ) :
    embed (Pi.single i n) = (n : ℝ) • basis i := by
  ext j
  rw [embed_apply,basis,Basis.unitsSMul_apply,Units.smul_def]
  simp [scale,std,Pi.single_apply,EuclideanSpace.single,div_eq_mul_inv]

private theorem embed_mem (w : Word) : embed w ∈ ambient := by
  have he : embed w = ∑ i, (w i : ℝ) • basis i := by
    rw [← std.toBasis.sum_repr (embed w)]
    conv_rhs =>
      arg 2
      ext i
      rw [basis, Basis.unitsSMul_apply, Units.smul_def, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [OrthonormalBasis.coe_toBasis_repr_apply]
    simp [std,scale,div_eq_mul_inv]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => by
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact ambient.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

private theorem ambient_group : ambient.toAddSubgroup = embed.range := by
  have h : ambient ≤ embed.range.toIntSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.single i 1, by simp [embed_single]⟩
  refine le_antisymm h ?_
  rintro _ ⟨w,rfl⟩
  exact embed_mem w

private theorem normalized_le (C : AddSubgroup Word) : normalized C ≤ ambient := by
  rintro _ ⟨w,_,rfl⟩
  exact embed_mem w

instance normalized_discrete (C : AddSubgroup Word) : DiscreteTopology (normalized C) := by
  have h : IsDiscrete (ambient : Set (Space 24)) := isDiscrete_iff_discreteTopology.mpr
    (inferInstance : DiscreteTopology ambient)
  exact isDiscrete_iff_discreteTopology.mp (h.mono (normalized_le C))

theorem normalized_lattice (hc : Code C) : IsZLattice ℝ (normalized C) := by
  constructor
  apply top_unique
  rw [← basis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (Submodule.smul_mem_iff _ (by norm_num : (8:ℝ) ≠ 0)).mp
  apply Submodule.subset_span
  refine mem_normalized.mpr ⟨Pi.single i 8, ?_, by rw [embed_single]; norm_num⟩
  refine ⟨0,Pi.single i 4,?_,?_,?_⟩
  · apply hc.even
    intro j
    rw [Pi.single_apply]
    split <;> norm_num
  · intro j
    rw [Pi.single_apply,Pi.single_apply]
    split <;> norm_num
  · simp [Pi.single_apply]

private theorem ambient_volume : ZLattice.covolume ambient volume = ((8:ℝ)^12)⁻¹ := by
  have hvol : volume.real (fundamentalDomain std.toBasis) = 1 := by
    rw [measureReal_congr (fundamentalDomain_ae_parallelepiped std.toBasis volume),
      measureReal_def, std.coe_toBasis, std.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain ambient volume
    (ZSpan.isAddFundamentalDomain basis volume), measureReal_fundamentalDomain basis volume
      std.toBasis, hvol, mul_one, Basis.det_apply, basis, Basis.toMatrix_unitsSMul,
    Matrix.det_diagonal]
  simp only [Function.comp_apply,scale,Units.val_mk0,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,inv_pow,show (24:ℕ) = 2*12 by decide,
    pow_mul,Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)]
  exact abs_of_pos (by positivity)

private theorem embed_inj : Function.Injective embed := by
  intro x y he
  ext i
  have h := congrArg (fun v : Space 24 => v i) he
  change (x i:ℝ) / Real.sqrt 8 = (y i:ℝ) / Real.sqrt 8 at h
  exact_mod_cast (div_left_inj₀ (by positivity : Real.sqrt 8 ≠ 0)).mp h

theorem volume_one (hc : Code C) (hi : C.index = 4096) :
    ZLattice.covolume (normalized C) volume = 1 := by
  have := normalized_lattice hc
  have h := ZLattice.covolume_div_covolume_eq_relIndex' _ _ (normalized_le C)
  rw [normalized, AddSubgroup.toIntSubmodule_toAddSubgroup, ambient_group, ambient_volume,
    AddMonoidHom.range_eq_map, AddSubgroup.relIndex_map_map_of_injective _ _ embed_inj,
    AddSubgroup.relIndex_top_right, raw_index hc, hi] at h
  rw [div_eq_iff (by positivity : ((8:ℝ)^12)⁻¹ ≠ 0)] at h
  norm_num at h
  exact h

#print axioms normalized_discrete
#print axioms normalized_lattice
#print axioms volume_one
end Sharpness.Packing.Leech
