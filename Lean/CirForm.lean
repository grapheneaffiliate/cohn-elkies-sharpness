import CirResidue

/-! The translated form with integral differences and a normalized linear coefficient at bad primes. -/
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

def delta (a : ℝ) (x y : Space d) := Q a (x+y) - Q a x

structure Sieve (L : Submodule ℤ (Space d)) (a : ℝ) (x : Space d) (n K : ℕ) : Prop where
  form : Form L a
  linear : a • x ∈ dual L
  clear : ∀ y ∈ dual L, (K:ℝ) • y ∈ L.map ((a • LinearMap.id : Space d →ₗ[ℝ] Space d).restrictScalars ℤ)
  hK : 0 < K
  primes : ∀ p : ℕ, p.Prime → p ∣ K → p ∣ n
  flat : ∀ y ∈ L, Multiple n (Q a y)
  unit : ∃ y ∈ L, Multiple n (Bval a x y - 1)

theorem delta_eq (a : ℝ) (x y : Space d) :
    delta a x y = Q a y + Bval a x y := by
  rw [delta,Q_sum];ring

theorem delta_add (a : ℝ) (x y z : Space d) :
    delta a x (y+z) = delta a x y + delta a x z + Bval a y z := by
  rw [delta_eq,delta_eq,delta_eq,Q_sum]
  simp only [Bval,inner_add_right];ring

theorem Sieve.integral (h : Sieve L a x n K) (hy : y ∈ L) :
    ∃ i : ℤ, delta a x y = i := by
  obtain ⟨i,hi⟩ := h.form.integral _ hy
  obtain ⟨j,hj⟩ := dual_pair h.linear hy
  rw [real_inner_smul_left] at hj
  exact ⟨i+j,by rw [delta_eq,Bval,hi,hj,Int.cast_add]⟩

theorem Sieve.polar (h : Sieve L a x n K) (hy : y ∈ L) (hz : z ∈ L) :
    Multiple n (Bval a y z) := by
  have he := (h.flat _ (L.add_mem hy hz)).sub ((h.flat _ hy).add (h.flat _ hz))
  rwa [Q_sum,add_sub_cancel_left] at he

theorem Sieve.mod_delta (h : Sieve L a x n K)
    (hy : y ∈ L) (hz : z-y ∈ mult L q) :
    Multiple q (delta a x z - delta a x y) := by
  have hp := pair_mult h.linear hz
  rw [real_inner_smul_left,inner_sub_right,mul_sub] at hp
  rw [delta_eq,delta_eq,Bval,Bval,add_sub_add_comm]
  exact (h.form.Q_diff hy hz).add hp

#print axioms delta_add
#print axioms Sieve.integral
#print axioms Sieve.polar
#print axioms Sieve.mod_delta
end Sharpness.Packing.Periodic.Circle
