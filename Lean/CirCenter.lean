import CirSharp
import CirShift

/-! The central complete sum vanishes at bad denominators and has a dimension-only bound everywhere. -/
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

variable [NeZero q]

theorem Sieve.center_drop (hs : Sieve (lattice B) a x n K)
    (hc : IsCoprime h (q:ℤ)) (hp : 1 < N) (hn : N ∣ n) (hq : N ∣ q) :
    gaussSum B a x h q 0 = 0 := by
  obtain ⟨m,rfl⟩ := hq
  have hm := Nat.pos_of_dvd_of_pos (dvd_mul_left m N) (NeZero.pos (N*m))
  obtain ⟨y,hy,hy'⟩ := hs.unit
  have hlt : m < N*m := by simpa using Nat.mul_lt_mul_of_pos_right hp hm
  refine char_kill (F:=finiteTwist B a x h (N*m) 0) (reduce B (N*m) (m • y))
    (chi h (N*m) m) ?_ (small_chi hc hm hlt)
  intro u
  rw [hs.move_zero ((lattice B).smul_of_tower_mem m hy),
    chi_eq (hs.shifted hn hy hy' (lift_mem _ _) m),chi_add]
  rw [finiteTwist,twist,inner_zero_left,chi_one (multiple_zero _),mul_one]

theorem Sieve.center_bound (hs : Sieve (lattice B) a x n K)
    (hc : IsCoprime h (q:ℤ)) : ‖gaussSum B a x h q 0‖^2 ≤ (q:ℝ)^d := by
  by_cases hk : K.Coprime q
  · exact twist_good hs (Submodule.zero_mem _) hc hk
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hk
  obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp hg
  rw [hs.center_drop hc hp.one_lt (hs.primes p hp h₁) h₂,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem Sieve.center_small (hs : Sieve (lattice B) a x n K)
    (hc : IsCoprime h (q:ℤ)) (hq : 1 < q) (hn : q ∣ n) :
    gaussSum B a x h q 0 = 0 :=
  hs.center_drop hc hq hn (dvd_refl _)

theorem center_one (B : Basis (Fin d) ℝ (Space d)) (a : ℝ) (x : Space d) :
    gaussSum B a x 0 1 0 = 1 := by
  simp [gaussSum,finiteTwist,twist,chi,wave_zero]

#print axioms Sieve.center_drop
#print axioms Sieve.center_bound
#print axioms center_one
end Sharpness.Packing.Periodic.Circle
