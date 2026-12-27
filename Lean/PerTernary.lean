import PerDiv
import PerThree

/-! A nontrivial congruence for the restriction of a scaled integral form to any triple. -/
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

theorem integer_one {x : ℝ} (hx : ∃ z : ℤ, x = z) : Multiple 1 x := by
  obtain ⟨z,hz⟩ := hx
  exact ⟨z,by simpa using hz⟩

theorem zero_triple (ℓ : ℕ) [Fact ℓ.Prime] (hx : Multiple n (Q a x))
    (hy : Multiple n (Q a y)) (hz : Multiple n (Q a z))
    (hxy : Multiple n (Bval a x y)) (hxz : Multiple n (Bval a x z))
    (hyz : Multiple n (Bval a y z)) :
    ∃ i j k : ℤ, (¬(ℓ:ℤ) ∣ i ∨ ¬(ℓ:ℤ) ∣ j ∨ ¬(ℓ:ℤ) ∣ k) ∧
      Multiple (n*ℓ) (Q a (mix x y z i j k)) := by
  obtain ⟨A,hA⟩ := hx
  obtain ⟨B,hB⟩ := hy
  obtain ⟨C,hC⟩ := hz
  obtain ⟨U,hU⟩ := hxy
  obtain ⟨V,hV⟩ := hxz
  obtain ⟨W,hW⟩ := hyz
  obtain ⟨i,j,k,h,α,hα⟩ := ternary_mod ℓ A B C U V W
  refine ⟨i,j,k,h,α,?_⟩
  rw [Q_mix,hA,hB,hC,hU,hV,hW,Nat.cast_mul,mul_assoc (n:ℝ) ℓ]
  have h' := congrArg (Int.cast (R:=ℝ)) hα
  push_cast at h'
  rw [← h']
  ring

theorem mod_cancel (hx : ∃ z : ℤ, r = z) (hn : ¬ Multiple ℓ r) (hh : Multiple ℓ (i*r)) :
    (ℓ:ℤ) ∣ i := by
  obtain ⟨j,rfl⟩ := hx
  rw [← Int.cast_mul,multiple_int] at hh
  have hp : Prime (ℓ:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : ℓ.Prime))
  exact (hp.dvd_mul.mp hh).resolve_right (fun h => hn (multiple_int.mpr h))

omit [Fact ℓ.Prime] in
theorem Saturated.reduce (hs : Saturated L a) (hℓ : 0 < ℓ)
    (hq : Multiple (ℓ*ℓ) (Q a x)) (hp : ∀ y ∈ L, Multiple ℓ (Bval a x y)) :
    x ∈ mult L ℓ := by
  have hne : (ℓ:ℝ) ≠ 0 := by positivity
  let _ : NeZero ℓ := ⟨hℓ.ne'⟩
  refine ⟨part ℓ x,hs.include_vector ?_ ?_,nat_part _⟩
  · obtain ⟨k,hk⟩ := hq
    exact ⟨k,by rw [part,Q_smul,hk,Nat.cast_mul];field_simp⟩
  intro y hy
  obtain ⟨k,hk⟩ := hp _ hy
  rw [Bval] at hk
  exact ⟨k,by rw [part,Bval,real_inner_smul_left,mul_left_comm,hk,inv_mul_cancel_left₀ hne]⟩

#print axioms zero_triple
#print axioms mod_cancel
#print axioms Saturated.reduce
end Sharpness.Packing.Periodic
