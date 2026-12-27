import PerTernary

/-! Isotropic residues avoiding up to two prescribed basis coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}

theorem Form.pivot (h : Form (lattice B) a) (hd : 5 ≤ d) (s : Finset (Fin d))
    (hs : s.card ≤ 2) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ x ∈ lattice B, Multiple ℓ (Q a x) ∧
      (∀ i ∈ s, ⟪reciprocal B i,x⟫ = 0) ∧
      ∃ i, ¬ Multiple ℓ ⟪reciprocal B i,x⟫ := by
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp
    (show 2 < sᶜ.card by rw [Finset.card_compl,Fintype.card_fin];omega)
  have hq (i : Fin d) := integer_one (h.integral _ (gen B i))
  have hb (i j : Fin d) := integer_one (h.pair (gen B i) (gen B j))
  obtain ⟨i,j,k,hn,hk⟩ := zero_triple ℓ (hq u) (hq v) (hq w) (hb u v) (hb u w) (hb v w)
  refine ⟨_,mix_mem (gen B u) (gen B v) (gen B w) i j k,by rwa [one_mul] at hk,?_,?_⟩
  · intro l hl
    have ne {t : Fin d} (ht : t ∈ sᶜ) : l ≠ t := fun e => Finset.mem_compl.mp ht (e ▸ hl)
    simp only [inner_mix,reciprocal_pair,ite_eq_right (ne hu),ite_eq_right (ne hv),
      ite_eq_right (ne hw),mul_zero,zero_add]
  rcases hn with hi|hj|hk'
  · refine ⟨u,?_⟩;simpa [inner_mix,reciprocal_pair,huv,huw,multiple_int] using hi
  · refine ⟨v,?_⟩;simpa [inner_mix,reciprocal_pair,huv.symm,hvw,multiple_int] using hj
  exact ⟨w,by simpa [inner_mix,reciprocal_pair,huw.symm,hvw.symm,multiple_int] using hk'⟩

theorem Form.three_pivots (h : Form L a) [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : 5 ≤ d) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ x ∈ L, ∃ y ∈ L, ∃ z ∈ L, Multiple ℓ (Q a x) ∧ Multiple ℓ (Q a y) ∧
      Multiple ℓ (Q a z) ∧
      ∃ u ∈ dual L, ∃ v ∈ dual L, ∃ w ∈ dual L,
        (¬Multiple ℓ ⟪u,x⟫) ∧ (¬Multiple ℓ ⟪v,y⟫) ∧ (¬Multiple ℓ ⟪w,z⟫) ∧
        ⟪u,y⟫ = 0 ∧ ⟪u,z⟫ = 0 ∧ ⟪v,z⟫ = 0 := by
  obtain ⟨B,rfl⟩ := lattice_frame L
  change Form (lattice B) a at h
  obtain ⟨x,hx,qx,_,u,hu⟩ := h.pivot hd ∅ (by simp) ℓ
  obtain ⟨y,hy,qy,hy',v,hv⟩ := h.pivot hd {u} (by simp) ℓ
  obtain ⟨z,hz,qz,hz',w,hw⟩ := h.pivot hd {u,v} (by
    simpa using Finset.card_insert_le u ({v} : Finset (Fin d))) ℓ
  have hm (i) : reciprocal B i ∈ dual (lattice B) := by
    rw [dual_lattice];exact gen _ _
  exact ⟨x,hx,y,hy,z,hz,qx,qy,qz,_,hm u,_,hm v,_,hm w,hu,hv,hw,hy' _ (by simp),
    hz' _ (by simp),hz' _ (by simp)⟩

#print axioms Form.pivot
#print axioms Form.three_pivots
end Sharpness.Packing.Periodic
