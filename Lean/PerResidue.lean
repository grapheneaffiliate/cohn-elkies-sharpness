import PerDirection

/-! Changing the representative modulo a period and aligning the unit in a cyclic slice. -/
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
variable {G D E T : ℕ} {e : Space d} {i j k : ℤ}

theorem Support.shift_int (h : Support L n X) (hx : x ∈ X) (hv : y ∈ L)
    (hi : (n:ℤ) ∣ i) : x+i • y ∈ X := by
  obtain ⟨k,rfl⟩ := hi
  rw [mul_smul,Nat.cast_smul_eq_nsmul ℤ]
  exact h.shift _ hx _ (L.smul_mem k hv)

theorem Support.shift_residue (h : Support L n X) (hv : y ∈ L) [NeZero n]
    (hx : x+(i:ZMod n).val • y ∈ X) : x+i • y ∈ X := by
  have hi : (n:ℤ) ∣ i-(i:ZMod n).val :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by
      rw [Int.cast_natCast,ZMod.natCast_zmod_val])
  have ht := h.shift_int hx hv hi
  rwa [sub_smul,Nat.cast_smul_eq_nsmul ℤ,add_assoc,add_sub_cancel] at ht

theorem Direction.adjust [NeZero n] (h : Direction L a q G e w)
    (hx : x ∈ L) (hk : coord n ⟪w,x⟫ = (k:ZMod n)) :
    ∃ z ∈ mult L n, Multiple q (⟪w,x+z⟫ - k) := by
  obtain ⟨v,hv,j,hj⟩ := h.unit
  obtain ⟨i,hi⟩ := dual_pair h.normal hx
  rw [hi,coord_of_int,ZMod.intCast_eq_intCast_iff_dvd_sub] at hk
  obtain ⟨l,hl⟩ := hk
  refine ⟨(k-i) • v,?_,(k-i)*j,?_⟩
  · rw [hl,mul_smul,Nat.cast_smul_eq_nsmul ℤ]
    exact mult_of_mem _ (L.smul_mem _ hv)
  rw [inner_add_right,hi,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,
    sub_eq_iff_eq_add.mp hj]
  push_cast
  ring

theorem unit_solution [NeZero n] (u : (ZMod n)ˣ) (j : ℤ) (l : ℕ) (hl : 0 < l) :
    ∃ i : ℤ, (i:ZMod n) = ↑u⁻¹ * (j:ZMod n) ∧
      (↑(n^l) : ℤ) ∣ (u:ZMod n).val * i - j := by
  obtain ⟨α,β,h⟩ := ((ZMod.val_coe_unit_coprime u).pow_right l).isCoprime
  have hd : (↑(n^l) : ℤ) ∣ (u:ZMod n).val * (α*j) - j := by
    refine ⟨-(β*j),?_⟩
    linear_combination j * h
  refine ⟨α*j,?_,hd⟩
  have h' := dvd_trans (show (n:ℤ) ∣ (↑(n^l) : ℤ) by
    exact_mod_cast dvd_pow_self n hl.ne') hd
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val] at h'
  rw [h',← mul_assoc,Units.inv_mul,one_mul]

#print axioms Support.shift_residue
#print axioms Direction.adjust
#print axioms unit_solution
end Sharpness.Packing.Periodic
