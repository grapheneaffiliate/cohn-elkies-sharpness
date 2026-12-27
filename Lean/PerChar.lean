import PerData
import Sharpness.Cyclic.Joined
import Sharpness.Slices

/-! Fractional phases and residues of integral pairings. -/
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

def part (n : ℕ) (x : Space d) := (n : ℝ)⁻¹ • x
def coord (n : ℕ) (r : ℝ) : ZMod n := ⌊r⌋

theorem coord_of_int (n : ℕ) (k : ℤ) : coord n k = k := by
  simp [coord]

theorem part_add (n : ℕ) (x y : Space d) : part n (x+y) = part n x + part n y := by
  simp [part,smul_add]

theorem part_smul (n j : ℕ) (x : Space d) : part n (j • x) = j • part n x := by
  exact smul_comm _ _ _

variable [NeZero n]

theorem part_nat (x : Space d) : part n (n • x) = x := by
  rw [part,← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) _

theorem nat_part (x : Space d) : n • part n x = x := by
  rw [← part_smul,part_nat]

theorem phase_coord (h : ∃ m : ℤ, ⟪x,y⟫ = m) (j : ZMod n) :
    phase (part n x) (j.val • y) = ZMod.stdAddChar (-(coord n ⟪x,y⟫ * j)) := by
  obtain ⟨m,hm⟩ := h
  have hc := ZMod.stdAddChar_coe (N:=n) (-(m * j.val : ℤ))
  push_cast at hc
  rw [ZMod.natCast_zmod_val] at hc
  rw [phase,part,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left,real_inner_smul_right,
    hm,coord_of_int,hc]
  push_cast
  congr 1
  ring

theorem phase_coord_scalar (h : ∃ m : ℤ, ⟪x,y⟫ = m) (j : ZMod n) :
    phase (part n (j.val • x)) y = ZMod.stdAddChar (-(coord n ⟪x,y⟫ * j)) := by
  rw [← phase_coord h,part_smul,phase,phase,← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left,real_inner_smul_right]

#print axioms nat_part
#print axioms phase_coord
#print axioms phase_coord_scalar
end Sharpness.Packing.Periodic
