import Sharpness.CECovolume

/-!
# Self-duality of integral lattices of covolume one

The integral Gram matrix has determinant one. Its adjugate gives integral
coordinates for each vector pairing integrally with the lattice basis.
-/

set_option autoImplicit false
noncomputable section
namespace Sharpness.Packing
open MeasureTheory Module
open scoped RealInnerProductSpace Matrix
variable {d : ℕ}

theorem mem_span_of_gram_det_one (B : Basis (Fin d) ℝ (Space d))
    (h : ∀ i j, ∃ m : ℤ, ⟪B i,B j⟫ = m)
    (hd : (Matrix.of fun i j => ⟪B i,B j⟫).det = 1)
    (x : Space d) (hx : ∀ i, ∃ m : ℤ, ⟪B i,x⟫ = m) :
    x ∈ Submodule.span ℤ (Set.range B) := by
  choose g hg using h
  let G := Matrix.of g
  have he : G.map (fun n : ℤ => (n : ℝ)) = Matrix.of fun i j => ⟪B i,B j⟫ := by
    ext i j
    exact (hg i j).symm
  have hgdet : G.det = 1 := by
    have hcast : (G.det : ℝ) = 1 := by rw [Int.cast_det,he,hd]
    exact_mod_cast hcast
  choose p hp using hx
  let c := G.adjugate *ᵥ p
  have hsolve : G *ᵥ c = p := by
    unfold c
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,hgdet,one_smul,Matrix.one_mulVec]
  let y : Space d := ∑ j, c j • B j
  have hy : y ∈ Submodule.span ℤ (Set.range B) := by
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  have heq : ∀ i, ⟪B i,x⟫ = ⟪B i,y⟫ := by
    intro i
    rw [hp i,← hsolve]
    change ((∑ j, g i j * c j : ℤ) : ℝ) = ⟪B i,∑ j, c j • B j⟫
    rw [Int.cast_sum,inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,hg,mul_comm]
  have hxy : x = y := by
    apply ext_inner_left ℝ
    intro v
    rw [← B.sum_repr v,sum_inner,sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left,real_inner_smul_left,heq]
  exact hxy.symm ▸ hy

theorem self_dual_of_integral (L : Submodule ℤ (Space d))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (h : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x,y⟫ = m)
    (hc : ZLattice.covolume L volume = 1) (x : Space d) :
    x ∈ L ↔ ∀ y ∈ L, ∃ m : ℤ, ⟪x,y⟫ = m := by
  refine ⟨h x,?_⟩
  intro hx
  have hrank : finrank ℤ L = d := by rw [ZLattice.rank ℝ L]; simp [Space]
  let b := finBasisOfFinrankEq ℤ L hrank
  let B := b.ofZLatticeBasis ℝ L
  have hB (i : Fin d) : B i ∈ L := by
    rw [show B i = (b i : Space d) from b.ofZLatticeBasis_apply ℝ L i]
    exact (b i).property
  have hd : (Matrix.of fun i j => ⟪B i,B j⟫).det = 1 := by
    simp only [B,Basis.ofZLatticeBasis_apply]
    rw [← covolume_sq_det L b,hc,one_pow]
  have he := mem_span_of_gram_det_one B (fun i j => h _ (hB i) _ (hB j)) hd x
    (fun i => by rw [real_inner_comm]; exact hx _ (hB i))
  rw [show Submodule.span ℤ (Set.range B) = L from b.ofZLatticeBasis_span ℝ L] at he
  exact he

#print axioms mem_span_of_gram_det_one
#print axioms self_dual_of_integral

end Sharpness.Packing
