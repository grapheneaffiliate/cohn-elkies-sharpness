import PerCongr

/-! Nonsingular local zeros lift to the square of the modulus by two explicit corrections. -/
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

def NullPair (L : Submodule ℤ (Space d)) (a : ℝ) (n : ℕ) : Prop :=
  ∃ x ∈ L, ∃ y ∈ L, Multiple n (Q a x) ∧ Multiple n (Bval a x y - 1)

theorem NullPair.weaken (h : NullPair L a n) (hd : m ∣ n) : NullPair L a m := by
  obtain ⟨x,hx,y,hy,hq,hb⟩ := h
  exact ⟨x,hx,y,hy,hq.weaken hd,hb.weaken hd⟩

theorem Saturated.pair_prime (hs : Saturated L a) [DiscreteTopology L] [IsZLattice ℝ L]
    (hd : 5 ≤ d) (ℓ : ℕ) [Fact ℓ.Prime] : NullPair L a ℓ := by
  obtain ⟨x,hx,hq,y,hy,hb⟩ := hs.smooth_prime hd ℓ
  have h : Form L a := hs.1
  obtain ⟨m,hm⟩ := h.pair hx hy
  rw [hm,multiple_int] at hb
  have hp : Prime (ℓ:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : ℓ.Prime))
  obtain ⟨u,v,he⟩ := hp.coprime_iff_not_dvd.mpr hb
  refine ⟨x,hx,v • y,L.smul_mem _ hy,hq,-u,?_⟩
  rw [← Int.cast_smul_eq_zsmul ℝ,B_smul_right,hm,Int.cast_neg]
  have ht := congrArg (Int.cast (R:=ℝ)) he
  push_cast at ht
  linarith

theorem NullPair.lift (h : NullPair L a n) (hf : Form L a) : NullPair L a (n*n) := by
  obtain ⟨x,hx,y,hy,⟨i,hi⟩,⟨j,hj⟩⟩ := h
  obtain ⟨k,hk⟩ := hf.integral _ hy
  let z := x + ((-(n:ℤ)*i) • y)
  have hz : z ∈ L := L.add_mem hx (L.smul_mem _ hy)
  have hq : Multiple (n*n) (Q a z) := by
    refine ⟨i^2*k-i*j,?_⟩
    dsimp only [z]
    rw [Q_sum,← Int.cast_smul_eq_zsmul ℝ,Q_smul,B_smul_right,hi,hk,sub_eq_iff_eq_add.mp hj]
    push_cast
    ring
  have hm : Multiple n (Bval a z y - 1) := by
    have ht : z-x ∈ mult L n := by
      rw [show z-x = (-(n:ℤ)*i) • y by dsimp [z];abel,neg_mul,neg_smul,mul_smul,
        Nat.cast_smul_eq_nsmul ℤ]
      exact (mult L n).neg_mem (mult_of_mem _ (L.smul_mem _ hy))
    have he := (hf.B_diff hx hy ht (show y-y ∈ mult L n by simp)).add
      (show Multiple n (Bval a x y - 1) from ⟨_,hj⟩)
    rwa [sub_add_sub_cancel] at he
  obtain ⟨l,hl⟩ := hm
  refine ⟨z,hz,(1-(n:ℤ)*l) • y,L.smul_mem _ hy,hq,-(l^2),?_⟩
  rw [← Int.cast_smul_eq_zsmul ℝ,B_smul_right,sub_eq_iff_eq_add.mp hl]
  push_cast
  ring

#print axioms Saturated.pair_prime
#print axioms NullPair.lift
end Sharpness.Packing.Periodic
