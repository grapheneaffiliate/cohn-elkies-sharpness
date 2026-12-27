import PerPivot

/-! A maximal integral lattice of rank at least five has a nonsingular zero at every prime. -/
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
variable {ℓ : ℕ} [Fact ℓ.Prime] {i j k : ℤ}

theorem Multiple.of_int_mul {u : ℝ} (hx : ∃ z : ℤ, u = z) (hi : (n:ℤ) ∣ i) :
    Multiple n (i*u) := by
  obtain ⟨k,rfl⟩ := hx
  rw [← Int.cast_mul,multiple_int]
  exact dvd_mul_of_dvd_left hi _

theorem pair_mult (hw : w ∈ dual L) (hx : x ∈ mult L n) : Multiple n ⟪w,x⟫ := by
  obtain ⟨y,hy,rfl⟩ := mem_mult.mp hx
  obtain ⟨k,hk⟩ := dual_pair hw hy
  exact ⟨k,by rw [← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right,hk]⟩

theorem Saturated.smooth_prime (hs : Saturated L a) [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : 5 ≤ d) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ x ∈ L, Multiple ℓ (Q a x) ∧ ∃ y ∈ L, ¬ Multiple ℓ (Bval a x y) := by
  by_contra! h
  have hf : Form L a := hs.1
  obtain ⟨x,hx,y,hy,z,hz,qx,qy,qz,u,hu,v,hv,w,hw,hux,hvy,hwz,huy,huz,hvz⟩ :=
    hf.three_pivots hd ℓ
  have bx := h x hx qx
  have by' := h y hy qy
  have bz := h z hz qz
  obtain ⟨i,j,k,hn,hq⟩ := zero_triple ℓ qx qy qz (bx _ hy) (bx _ hz) (by' _ hz)
  have hmix := hs.reduce (Fact.out : ℓ.Prime).pos hq (by
    intro t ht
    rw [B_mix]
    exact (((bx t ht).mul i).add ((by' t ht).mul j)).add ((bz t ht).mul k))
  have hi : (ℓ:ℤ) ∣ i := by
    have hm := pair_mult hu hmix
    rw [inner_mix,huy,huz,mul_zero,mul_zero,add_zero,add_zero] at hm
    exact mod_cancel (dual_pair hu hx) hux hm
  have hj : (ℓ:ℤ) ∣ j := by
    have hm := pair_mult hv hmix
    rw [inner_mix,hvz,mul_zero,add_zero,add_comm] at hm
    have hm' := hm.sub (Multiple.of_int_mul (dual_pair hv hx) hi)
    rw [add_sub_cancel_right] at hm'
    exact mod_cancel (dual_pair hv hy) hvy hm'
  have hk : (ℓ:ℤ) ∣ k := by
    have hm := pair_mult hw hmix
    rw [inner_mix,add_comm] at hm
    have hm' := hm.sub ((Multiple.of_int_mul (dual_pair hw hx) hi).add
      (Multiple.of_int_mul (dual_pair hw hy) hj))
    rw [add_sub_cancel_right] at hm'
    exact mod_cancel (dual_pair hw hz) hwz hm'
  exact hn.elim (· hi) fun h => h.elim (· hj) (· hk)

#print axioms pair_mult
#print axioms Saturated.smooth_prime
end Sharpness.Packing.Periodic
