import CirChar
import CirSplit

/-! The complete quadratic sum with a linear twist and the character attached to a shift. -/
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

def twist (a : ℝ) (x : Space d) (h : ℤ) (q : ℕ) (ξ y : Space d) :=
  chi h q (delta a x y) * chi 1 q ⟪ξ,y⟫

theorem twist_norm (a : ℝ) (x : Space d) (h : ℤ) (q : ℕ) (ξ y : Space d) :
    ‖twist a x h q ξ y‖ = 1 := by rw [twist,norm_mul,chi_norm,chi_norm,mul_one]

theorem twist_add (a : ℝ) (x : Space d) (h : ℤ) (q : ℕ) (ξ y z : Space d) :
    twist a x h q ξ (y+z) = twist a x h q ξ y * twist a x h q ξ z *
      chi h q (Bval a y z) := by
  simp only [twist,delta_add,inner_add_right,chi_add];ring

variable [NeZero q]

theorem Sieve.twist_mod (hs : Sieve L a x n K) (hξ : ξ ∈ dual L) (hy : y ∈ L)
    (hz : z-y ∈ mult L q) (h : ℤ) :
    twist a x h q ξ z = twist a x h q ξ y := by
  have hi := pair_mult hξ hz
  rw [inner_sub_right] at hi
  rw [twist,twist,chi_eq (hs.mod_delta hy hz),chi_eq hi]

def finiteTwist (B : Basis (Fin d) ℝ (Space d)) (a : ℝ) (x : Space d)
    (h : ℤ) (q : ℕ) (ξ : Space d) (u : Residues d q) := twist a x h q ξ (lift B u)

def bil (B : Basis (Fin d) ℝ (Space d)) (a : ℝ) (h : ℤ) (q : ℕ) (u v : Residues d q) :=
  chi h q (Bval a (lift B u) (lift B v))

theorem Sieve.translate (hs : Sieve (lattice B) a x n K) (hξ : ξ ∈ dual (lattice B))
    (h : ℤ) (u v : Residues d q) :
    finiteTwist B a x h q ξ (u+v) =
      finiteTwist B a x h q ξ u * finiteTwist B a x h q ξ v * bil B a h q u v := by
  unfold finiteTwist bil
  rw [hs.twist_mod hξ ((lattice B).add_mem (lift_mem _ u) (lift_mem _ v)) (lift_add _ u v),
    twist_add]

theorem bil_add (hf : Form (lattice B) a) (h : ℤ) (u v w : Residues d q) :
    bil B a h q u (v+w) = bil B a h q u v * bil B a h q u w := by
  have ht := hf.B_mult (lift_mem B u) (lift_add B v w)
  have he (x y z : Space d) :
      Bval a x (y-z) = Bval a x y - Bval a x z := by rw [Bval,Bval,Bval,inner_sub_right,mul_sub]
  rw [he] at ht
  unfold bil
  rw [chi_eq ht,B_comm a _ (_+_),B_add,B_comm _ _ (lift B u),B_comm _ (lift B w),chi_add]

#print axioms Sieve.twist_mod
#print axioms Sieve.translate
#print axioms bil_add
end Sharpness.Packing.Periodic.Circle
