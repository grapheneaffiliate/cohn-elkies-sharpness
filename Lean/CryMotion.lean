import OrbTypes

/-! Euclidean symmetries, right quotients and the commutator law. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon.Crystal
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {S T G : Motion d} {U V : Orth d} {K : ℝ}

def Preserves (X : Set (Space d)) (T : Motion d) :=
  ∀ x, T x ∈ X ↔ x ∈ X

def translate (x : Space d) : Motion d := ⟨ident d,x⟩
def compose (S T : Motion d) : Motion d := ⟨T.O.trans S.O,S T.b⟩
def reverse (S : Motion d) : Motion d := ⟨S.O.symm,-(S.O.symm S.b)⟩
def divRight (S T : Motion d) := compose S (reverse T)
def bracket (S T : Motion d) := divRight (compose S T) (compose T S)

theorem motion_zero (T : Motion d) : T 0 = T.b := by
  change T.O 0+T.b = _
  rw [map_zero,zero_add]

theorem motion_dist (T : Motion d) (x y : Space d) : dist (T x) (T y) = dist x y := by
  change dist (T.O x+T.b) (T.O y+T.b) = _
  rw [dist_add_right,T.O.dist_map]

theorem composition (S T : Motion d) (x : Space d) : compose S T x = S (T x) := by
  change S.O (T.O x) + (S.O T.b + S.b) = S.O (T.O x + T.b) + S.b
  rw [map_add,add_assoc]

theorem left_rev (T : Motion d) (x : Space d) : reverse T (T x) = x := by
  change T.O.symm (T.O x + T.b) + -(T.O.symm T.b) = x
  rw [map_add,T.O.symm_apply_apply,add_neg_cancel_right]

theorem right_rev (T : Motion d) (x : Space d) : T (reverse T x) = x := by
  change T.O (T.O.symm x + -(T.O.symm T.b)) + T.b = x
  rw [map_add,map_neg,T.O.apply_symm_apply,T.O.apply_symm_apply,neg_add_cancel_right]

theorem div_apply (S T : Motion d) (x : Space d) : divRight S T (T x) = S x := by
  rw [divRight,composition,left_rev]

theorem div_rot (S T : Motion d) (x : Space d) : (divRight S T).O (T.O x) = S.O x := by
  change S.O (T.O.symm (T.O x)) = _
  rw [T.O.symm_apply_apply]

theorem bracket_apply (S T : Motion d) (x : Space d) :
    bracket S T (T (S x)) = S (T x) := by
  rw [bracket,← composition T S,div_apply,composition]

theorem bracket_rot (S T : Motion d) (x : Space d) :
    (bracket S T).O (T.O (S.O x)) = S.O (T.O x) :=
  div_rot (compose S T) (compose T S) x

theorem Preserves.compose (hs : Preserves X S) (ht : Preserves X T) :
    Preserves X (Crystal.compose S T) := by
  intro x
  rw [composition,hs,ht]

theorem Preserves.reverse (hs : Preserves X S) : Preserves X (Crystal.reverse S) := by
  intro x
  rw [← hs (Crystal.reverse S x),right_rev]

theorem Preserves.div (hs : Preserves X S) (ht : Preserves X T) :
    Preserves X (divRight S T) := hs.compose ht.reverse

theorem Preserves.bracket (hs : Preserves X S) (ht : Preserves X T) :
    Preserves X (Crystal.bracket S T) := (hs.compose ht).div (ht.compose hs)

#print axioms bracket_rot
#print axioms Preserves.bracket
end Sharpness.Packing.Horizon.Crystal
