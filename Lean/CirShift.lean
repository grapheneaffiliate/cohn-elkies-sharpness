import CirTwist

/-! A translated character sum vanishes at every denominator sharing a prime with the sieve modulus. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Circle
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

open Rigid
variable {P : Params} {n m q N : ℕ}
variable {K T U : ℕ} {A t u v c β : ℝ} {ξ : Space d} {h j k : ℤ}

theorem Sieve.shifted (hs : Sieve L a x n K) (hp : N ∣ n)
    (hy : y ∈ L) (hb : Multiple n (Bval a x y - 1)) (hz : z ∈ L) (m : ℕ) :
    Multiple (N*m) (delta a x (m • y+z) - (m+delta a x z)) := by
  obtain ⟨k,hk⟩ := (hs.flat _ hy).weaken hp
  obtain ⟨i,hi⟩ := hb.weaken hp
  obtain ⟨j,hj⟩ := (hs.polar hy hz).weaken hp
  refine ⟨m*k+i+j,?_⟩
  rw [delta_add,delta_eq a x (m • y),← Nat.cast_smul_eq_nsmul ℝ,Q_smul,B_smul_left,
    B_smul_right,hk,hj,sub_eq_iff_eq_add.mp hi]
  push_cast
  ring

theorem Sieve.move_zero [NeZero q] (hs : Sieve (lattice B) a x n K)
    (hy : y ∈ lattice B) (h : ℤ) (u : Residues d q) :
    finiteTwist B a x h q 0 (reduce B q y+u) = chi h q (delta a x (y+lift B u)) := by
  have ht := (lattice B).add_mem hy (lift_mem B u)
  have hz : lift B (reduce B q y+u) - (y+lift B u) ∈ mult (lattice B) q := by
    rw [← red_eq (lift_mem _ _) ht,red_lift,red_add _ hy (lift_mem _ _),red_lift]
  rw [finiteTwist,hs.twist_mod ((dual (lattice B)).zero_mem) ht hz,twist,inner_zero_left,
    chi_one (multiple_zero q),mul_one]

theorem small_chi [NeZero q] (hc : IsCoprime h (q:ℤ)) (hm : 0 < m) (hlt : m < q) :
    chi h q m ≠ 1 := by
  intro he
  have ht := of_chi_one hc (show ∃ i : ℤ, (m:ℝ) = i from ⟨m,by simp⟩) he
  have hi : (q:ℤ) ∣ (m:ℤ) := multiple_int.mp (by rwa [Int.cast_natCast])
  exact hlt.not_ge (Nat.le_of_dvd hm (by exact_mod_cast hi))

#print axioms Sieve.shifted
#print axioms Sieve.move_zero
#print axioms small_chi
end Sharpness.Packing.Periodic.Circle
