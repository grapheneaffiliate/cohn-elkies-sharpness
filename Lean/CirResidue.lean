import PerScale

/-! Coordinates modulo a lattice multiple, with a fixed lift for every residue. -/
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

abbrev Residues (d q : ℕ) := Fin d → ZMod q

def reduce (B : Basis (Fin d) ℝ (Space d)) (q : ℕ) (x : Space d) : Residues d q :=
  fun i => coord q ⟪reciprocal B i,x⟫

def lift (B : Basis (Fin d) ℝ (Space d)) {q : ℕ} (u : Residues d q) : Space d :=
  ∑ i, (u i).val • B i

theorem lift_mem (B : Basis (Fin d) ℝ (Space d)) (u : Residues d q) :
    lift B u ∈ lattice B :=
  (lattice B).sum_mem fun i _ => (lattice B).smul_of_tower_mem _ (gen B i)

theorem lift_pair (B : Basis (Fin d) ℝ (Space d)) (u : Residues d q) (i : Fin d) :
    ⟪reciprocal B i,lift B u⟫ = (u i).val := by
  rw [lift,_root_.inner_sum]
  simp [← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right,reciprocal_pair]

theorem red_add (q : ℕ) (hx : x ∈ lattice B) (hy : y ∈ lattice B) :
    reduce B q (x+y) = reduce B q x + reduce B q y := by
  funext i
  obtain ⟨j,hj⟩ := lattice_mem.mp hx i
  obtain ⟨k,hk⟩ := lattice_mem.mp hy i
  simp only [reduce,Pi.add_apply,inner_add_right,reciprocal_apply,hj,hk]
  rw [← Int.cast_add,coord_of_int,coord_of_int,coord_of_int,Int.cast_add]

theorem red_mul (q n : ℕ) (hx : x ∈ lattice B) :
    reduce B q (n • x) = n • reduce B q x := by
  funext i
  obtain ⟨j,hj⟩ := lattice_mem.mp hx i
  rw [← reciprocal_apply] at hj
  simp only [reduce,Pi.smul_apply,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right,hj]
  rw [← Int.cast_natCast,← Int.cast_mul,coord_of_int,coord_of_int,Int.cast_mul,Int.cast_natCast,
    nsmul_eq_mul]

variable [NeZero q]
theorem red_lift (B : Basis (Fin d) ℝ (Space d)) (u : Residues d q) :
    reduce B q (lift B u) = u := by
  funext i
  rw [reduce,lift_pair,← Int.cast_natCast,coord_of_int,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem red_zero (hx : x ∈ lattice B) : reduce B q x = 0 ↔ x ∈ mult (lattice B) q := by
  constructor
  · intro he
    refine ⟨part q x,lattice_mem.mpr ?_,nat_part _⟩
    intro i
    obtain ⟨j,hj⟩ := lattice_mem.mp hx i
    have hi := congrFun he i
    rw [reduce,reciprocal_apply,hj,coord_of_int,Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
    obtain ⟨k,rfl⟩ := hi
    refine ⟨k,?_⟩
    rw [← reciprocal_apply,part,real_inner_smul_right,reciprocal_apply,hj,
      Int.cast_mul,Int.cast_natCast,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne q))]
  rintro ⟨y,hy,rfl⟩
  change reduce B q (q • y) = 0
  rw [red_mul _ _ hy]
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]

#print axioms lift_pair
#print axioms red_add
#print axioms red_mul
#print axioms red_lift
#print axioms red_zero
end Sharpness.Packing.Periodic.Circle
