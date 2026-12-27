import Sharpness.CEFiniteLattice
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# An explicit even unimodular lattice in eight dimensions

Take the vector with all coordinates 1/2, then eᵢ − e₇ for 1 ≤ i ≤ 6,
and finally 2e₇. The determinant is the product of the triangular
diagonal. Pairing the nine points consisting of the origin and these
generators gives the even squared-distance grid for their integer hull.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open Module MeasureTheory ZSpan
open scoped RealInnerProductSpace
noncomputable section
namespace Sharpness.Packing
namespace Eight

private def std := EuclideanSpace.basisFun (Fin 8) ℝ

private def half : Space 8 := WithLp.toLp 2 (fun _ => (1/2 : ℝ))
private def u (i : Fin 8) : Space 8 := EuclideanSpace.single i 1

/-- The half vector, six differences and the doubled last coordinate. -/
def generators (i : Fin 8) : Space 8 :=
  if i = 0 then half else if i = 7 then u 7 + u 7 else u i - u 7

private theorem u_apply (i j : Fin 8) : u i j = if j = i then 1 else 0 :=
  by simp [u,EuclideanSpace.single]

private theorem entry (i j : Fin 8) : std.toBasis.toMatrix generators i j = generators j i := by
  rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  exact EuclideanSpace.basisFun_repr _ _ _ _

private theorem triangular : (std.toBasis.toMatrix generators).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  have hj : j ≠ 0 := by omega
  have hi : i ≠ 7 := by omega
  rw [entry, generators, ite_eq_right hj]
  split <;> simp [u_apply,hi,hij.ne]

private theorem diagonal (i : Fin 8) : std.toBasis.toMatrix generators i i =
    if i = 0 then 1/2 else if i = 7 then 2 else 1 := by
  rw [entry,generators]
  split_ifs with hi hj
  · rfl
  · subst i
    norm_num [u_apply]
  · simp [u_apply,hj]

private theorem determinant : std.toBasis.det generators = 1 := by
  rw [Basis.det_apply,Matrix.det_of_isLowerTriangular _ triangular]
  simp only [diagonal]
  norm_num [Fin.prod_univ_succ]

private theorem basis_property :
    LinearIndependent ℝ generators ∧ Submodule.span ℝ (Set.range generators) = ⊤ :=
  std.toBasis.is_basis_iff_det.mpr (by rw [determinant]; exact isUnit_one)

def basis : Basis (Fin 8) ℝ (Space 8) := Basis.mk basis_property.1 basis_property.2.ge

theorem basis_eq : ⇑basis = generators := Basis.coe_mk ..

def lattice : Submodule ℤ (Space 8) := Submodule.span ℤ (Set.range basis)

instance : DiscreteTopology lattice := by unfold lattice; infer_instance
instance : IsZLattice ℝ lattice := by unfold lattice; infer_instance

theorem volume_one : ZLattice.covolume lattice volume = 1 := by
  have hvol : volume.real (fundamentalDomain std.toBasis) = 1 := by
    rw [measureReal_congr (fundamentalDomain_ae_parallelepiped std.toBasis volume),
      measureReal_def, std.coe_toBasis, std.volume_parallelepiped, ENNReal.toReal_one]
  have hv : Subtype.val ∘ (basis.restrictScalars ℤ) = generators := by
    rw [← basis_eq]
    exact funext (basis.restrictScalars_apply ℤ)
  rw [ZLattice.covolume_eq_det_mul_measureReal lattice volume
    (basis.restrictScalars ℤ) std.toBasis, hvol, mul_one]
  change |std.toBasis.det (Subtype.val ∘ (basis.restrictScalars ℤ))| = 1
  rw [hv,determinant,abs_one]

private theorem uh (i : Fin 8) : ⟪u i,half⟫ = 1/2 := by
  rw [u,EuclideanSpace.inner_single_left,map_one, one_mul]
  rfl

private theorem hu (i : Fin 8) : ⟪half,u i⟫ = 1/2 := by rw [real_inner_comm, uh]

private theorem uu (i j : Fin 8) : ⟪u i,u j⟫ = if i = j then 1 else 0 := by
  unfold u
  rw [EuclideanSpace.inner_single_left,map_one, one_mul]
  exact u_apply j i

private theorem hh : ⟪half,half⟫ = 2 := by
  rw [PiLp.inner_apply]
  norm_num [half, Real.inner_apply]

private theorem norm_even (i : Fin 8) : ∃ m : ℕ, ‖generators i‖^2 = 2*m := by
  rw [← real_inner_self_eq_norm_sq, generators]
  split_ifs with h0 h7
  · exact ⟨1,by rw [hh]; norm_num⟩
  · exact ⟨2,by simp only [inner_add_left, inner_add_right, uu]; norm_num⟩
  · exact ⟨1,by simp only [inner_sub_left, inner_sub_right, uu]; norm_num [h7, Ne.symm h7]⟩

private theorem pair_int (i j : Fin 8) : ∃ n : ℤ, ⟪generators i, generators j⟫ = n := by
  rw [generators,generators]
  split_ifs <;>
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,hh,uh,hu,uu] <;>
    (try split_ifs) <;>
    norm_num <;>
    solve | (refine ⟨0,?_⟩; norm_num) | (refine ⟨1,?_⟩; norm_num) |
      (refine ⟨2,?_⟩; norm_num) | (refine ⟨-2,?_⟩; norm_num) |
      (refine ⟨4,?_⟩; norm_num)

private def points : Set (Space 8) := insert 0 (Set.range generators)

private theorem grid : SquaredGrid 2 points := by
  intro x hx y hy hne
  rcases hx with h | ⟨i,rfl⟩ <;> rcases hy with h' | ⟨j,rfl⟩
  · exact (hne (h.trans h'.symm)).elim
  · rw [h,dist_zero_left]
    exact norm_even j
  · rw [h',dist_zero_right]
    exact norm_even i
  · obtain ⟨a,ha⟩ := norm_even i
    obtain ⟨b,hb⟩ := norm_even j
    obtain ⟨n,hn⟩ := pair_int i j
    have he : dist (generators i) (generators j)^2 = 2*((a+b-n : ℤ) : ℝ) := by
      rw [dist_eq_norm, norm_sub_sq_real,ha,hb,hn]
      push_cast
      ring
    have hpos : (0:ℝ) ≤ ((a+b-n : ℤ) : ℝ) := by
      linarith only [he,sq_nonneg (dist (generators i) (generators j))]
    have hnonneg : 0 ≤ (a+b-n : ℤ) := by exact_mod_cast hpos
    refine ⟨(a+b-n : ℤ).toNat,?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg, he]

private theorem lattice_eq : lattice = hullZ points := by
  unfold lattice hullZ
  rw [basis_eq]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_range_self i),0,Set.mem_insert _ _,by simp⟩
  · have hsub : points ⊆ Submodule.span ℤ (Set.range generators) :=
      Set.insert_subset (Submodule.zero_mem _) Submodule.subset_span
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Submodule.sub_mem _ (hsub hx) (hsub hy)

theorem integral : IntegralHull lattice := by
  rw [lattice_eq]
  exact fun _ hx _ hy => hullZ_integral grid hx hy

theorem even_norm : ∀ x ∈ lattice, ∃ m : ℕ, ‖x‖^2 = 2*m := by
  rw [lattice_eq]
  exact fun _ hx => hullZ_even grid hx

theorem separated : Separated (Real.sqrt 2) (lattice : Set (Space 8)) := by
  rw [lattice_eq]
  exact hullZ_separated grid

/-- The lower bound on distances is attained by the first generator. -/
theorem attained : ∃ x ∈ lattice, ‖x‖ = Real.sqrt 2 := by
  refine ⟨generators 0,?_,?_⟩
  · unfold lattice
    rw [basis_eq]
    exact Submodule.subset_span (Set.mem_range_self _)
  · have he : ‖generators 0‖^2 = 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hh
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt he)

end Eight

/-- The explicit eight-dimensional lattice gives an even unimodular
certificate at separation √2. -/
theorem eight_lattice : EvenCertificate 8 (Real.sqrt 2) :=
  ⟨Eight.lattice,inferInstance,inferInstance,Eight.integral,Eight.volume_one,
    Eight.even_norm,Eight.separated⟩

#print axioms Eight.volume_one
#print axioms Eight.attained
#print axioms eight_lattice

end Sharpness.Packing
