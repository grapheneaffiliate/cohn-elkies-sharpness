import CirRadical
import CirSumBound

/-! Complete sums with every linear twist, sharp when the modulus is prime to the clearing factor. -/
set_option autoImplicit false
set_option maxHeartbeats 140000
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

def gaussSum (B : Basis (Fin d) ℝ (Space d)) (a : ℝ) (x : Space d)
    (h : ℤ) (q : ℕ) [NeZero q] (ξ : Space d) := ∑ u, finiteTwist B a x h q ξ u

theorem twist_bound (hs : Sieve (lattice B) a x n K) (hξ : ξ ∈ dual (lattice B))
    (hc : IsCoprime h (q:ℤ)) :
    ‖gaussSum B a x h q ξ‖^2 ≤ ((K:ℝ)^d) * (q:ℝ)^d :=
  sum_bound (F:=finiteTwist B a x h q ξ) (fun _ => twist_norm _ _ _ _ _ _) hs.hK (hs.corr_support hξ hc)

omit [NeZero q] in
theorem coprime_kill (hk : K.Coprime q) (u : Residues d q) (hu : K • u = 0) :
    u = 0 := by
  funext i
  have hi := congrFun hu i
  rw [Pi.smul_apply,nsmul_eq_mul,Pi.zero_apply] at hi
  exact ((ZMod.isUnit_iff_coprime K q).mpr hk).mul_left_cancel (by rw [Pi.zero_apply,mul_zero];exact hi)

theorem twist_good (hs : Sieve (lattice B) a x n K) (hξ : ξ ∈ dual (lattice B))
    (hc : IsCoprime h (q:ℤ)) (hk : K.Coprime q) :
    ‖gaussSum B a x h q ξ‖^2 ≤ (q:ℝ)^d := by
  have ht (u : Residues d q) (hu : corr (finiteTwist B a x h q ξ) u ≠ 0) : (1:ℕ) • u = 0 := by
    rw [one_smul]
    exact coprime_kill hk u (hs.corr_support hξ hc u hu)
  simpa only [Nat.cast_one,one_pow,one_mul,gaussSum] using
    sum_bound (F:=finiteTwist B a x h q ξ) (fun _ => twist_norm _ _ _ _ _ _) (by decide : 0 < 1) ht

#print axioms twist_bound
#print axioms twist_good
end Sharpness.Packing.Periodic.Circle
