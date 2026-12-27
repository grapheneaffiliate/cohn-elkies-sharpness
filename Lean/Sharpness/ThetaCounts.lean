import Sharpness.ThetaCountsSingle

/-!
# Products of theta coefficients are block counts

A point in a total shell decomposes uniquely into its vector of individual
shell indices and one representative from each corresponding block.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Sharpness.ThetaFour
noncomputable section
open Finset

variable {h : ℕ}

private abbrev Indices (h n : ℕ) :=
  ↥(finsuppAntidiag (univ : Finset (Fin h)) n)

private abbrev Fibers (s : Fin h → Bool) {n : ℕ} (p : Indices h n) :=
  (i : Fin h) → ↥(blockWeight (s i) ⁻¹' {p.val i})

private abbrev Pieces (s : Fin h → Bool) (n : ℕ) :=
  Σ p : Indices h n, Fibers s p

private def combine (s : Fin h → Bool) (n : ℕ) (a : Pieces s n) :
    weight s ⁻¹' {n} := by
  refine ⟨fun i => (a.2 i).val,?_⟩
  change ∑ i, blockWeight (s i) (a.2 i).val = n
  exact (sum_congr rfl (fun i _ => show blockWeight (s i) (a.2 i).val = a.1.val i from
    (a.2 i).property)).trans (mem_finsuppAntidiag.mp a.1.property).1

private theorem combine_bijective (s : Fin h → Bool) (n : ℕ) :
    Function.Bijective (combine s n) := by
  constructor
  · rintro ⟨p,x⟩ ⟨q,y⟩ he
    have hxy (i : Fin h) : (x i).val = (y i).val :=
      congrArg (fun z : weight s ⁻¹' {n} => z.val i) he
    have hpq : p = q := by
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      have hx : blockWeight (s i) (x i).val = p.val i := (x i).property
      have hy : blockWeight (s i) (y i).val = q.val i := (y i).property
      exact hx.symm.trans ((congrArg _ (hxy i)).trans hy)
    subst q
    exact congrArg (Sigma.mk p) (funext fun i => Subtype.ext (hxy i))
  · rintro ⟨x,hx⟩
    let f := Finsupp.equivFunOnFinite.symm (fun i => blockWeight (s i) (x i))
    have hf (i : Fin h) : f i = blockWeight (s i) (x i) :=
      by simp [f]
    have hp : f ∈ finsuppAntidiag univ n := by
      refine mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩
      exact (sum_congr rfl (fun i _ => hf i)).trans hx
    exact ⟨⟨⟨f,hp⟩,fun i => ⟨x i,(hf i).symm⟩⟩,rfl⟩

private def shellDecomp (s : Fin h → Bool) (n : ℕ) :
    Pieces s n ≃ (weight s ⁻¹' {n}) :=
  Equiv.ofBijective _ (combine_bijective s n)

local instance blockFintype (b : Bool) (n : ℕ) : Fintype (blockWeight b ⁻¹' {n}) :=
  Fintype.ofFinite _

instance weightFinite (s : Fin h → Bool) (n : ℕ) : Finite (weight s ⁻¹' {n}) :=
  Finite.of_equiv _ (shellDecomp s n)

theorem mass_prod (s : Fin h → Bool) (w : Fin h → Z4 → ℝ) (n : ℕ) :
    Packing.Asym.mass (weight s) (fun x => ∏ i, w i (x i)) n =
      (∏ i, PowerSeries.mk (Packing.Asym.mass (blockWeight (s i)) (w i))).coeff n := by
  classical
  calc
    _ = ∑ p : Indices h n, ∏ i, Packing.Asym.mass (blockWeight (s i)) (w i) (p.val i) := by
      unfold Packing.Asym.mass
      rw [← (shellDecomp s n).tsum_eq,tsum_fintype,Fintype.sum_sigma]
      apply sum_congr rfl
      intro p _
      simp_rw [tsum_fintype]
      exact (Fintype.prod_sum (fun i (x : blockWeight (s i) ⁻¹' {p.val i}) =>
        w i x.val)).symm
    _ = _ := by
      rw [PowerSeries.coeff_prod]
      simp_rw [PowerSeries.coeff_mk]
      exact sum_attach (finsuppAntidiag (univ : Finset (Fin h)) n)
        (fun p => ∏ i, Packing.Asym.mass (blockWeight (s i)) (w i) (p i))

theorem mass_shifted (s : Fin h → Bool) (n : ℕ) :
    Packing.Asym.mass (weight s) (fun _ => 1) n =
      (∏ i, if s i then 2*V else U+V).coeff n := by
  have hm := mass_prod s (fun _ _ => 1) n
  simp only [prod_const_one] at hm
  rw [hm]
  congr 1
  apply prod_congr rfl
  intro i _
  ext j
  rw [PowerSeries.coeff_mk]
  cases s i
  · exact raw_eq j
  · exact block_half j

theorem mass_signed (s : Fin h → Bool) (n : ℕ) :
    Packing.Asym.mass (weight (fun _ : Fin h => false)) (sign s) n =
      (∏ i, if s i then U-V else U+V).coeff n := by
  unfold sign
  rw [mass_prod (fun _ : Fin h => false) (fun i => blockSign (s i))]
  congr 1
  apply prod_congr rfl
  intro i _
  ext j
  rw [PowerSeries.coeff_mk]
  cases s i
  · exact raw_eq j
  · exact block_signed j

#print axioms weightFinite
#print axioms mass_prod
#print axioms mass_shifted
#print axioms mass_signed

end
end Sharpness.ThetaFour
