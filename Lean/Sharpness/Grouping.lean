import Sharpness.Correlation

/-!
# Slicing the finite transform

Only the characters of x and η remain outside their respective groups.
The normalization belongs to the inverse expansion.
-/

set_option autoImplicit false
namespace Sharpness.Motif

open Finset

variable {n d : ℕ} [NeZero n]

noncomputable def invFactor (χ : AddChar (ZMod n) ℂ)
    (x : ZMod n) (z : Tail n d) (ξ : ZMod n) (ζ : Tail n d) : ℂ :=
  (Fintype.card (H n d) : ℂ)⁻¹ * χ (x * ξ + dot z ζ)

omit [NeZero n] in
noncomputable def fwdFactor (χ : AddChar (ZMod n) ℂ)
    (η : ZMod n) (ζ : Tail n d) (y : ZMod n) (z : Tail n d) : ℂ :=
  χ (-(y * η + dot z ζ))

theorem grouped_forward (χ : AddChar (ZMod n) ℂ) (S : Finset (H n d))
    (ξ η : ZMod n) (ζ : Tail n d) :
    (spectrum χ S (ξ,η,ζ) : ℂ) = ∑ x : ZMod n, χ (-(x*ξ)) *
      ∑ y : ZMod n, ∑ z : Tail n d, fwdFactor χ η ζ y z * (correlation S (x,y,z) : ℂ) := by
  rw [forward]
  simp only [H, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  simp only [pair, fwdFactor]
  rw [show -(x*ξ + y*η + dot z ζ) = -(x*ξ) + -(y*η + dot z ζ) by ring,
    χ.map_add_eq_mul, mul_assoc]

theorem grouped_inverse (χ : AddChar (ZMod n) ℂ) (hi : Function.Injective χ)
    (S : Finset (H n d)) (x y : ZMod n) (z : Tail n d) :
    (correlation S (x,y,z) : ℂ) = ∑ η : ZMod n, χ (η*y) *
      ∑ ξ : ZMod n, ∑ ζ : Tail n d, invFactor χ x z ξ ζ * (spectrum χ S (ξ,η,ζ) : ℂ) := by
  rw [inverse χ hi]
  simp only [H, Fintype.sum_prod_type, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun ξ _ =>
    Finset.sum_congr rfl fun ζ _ => ?_
  simp only [pair, invFactor]
  rw [show x*ξ + y*η + dot z ζ = η*y + (x*ξ + dot z ζ) by ring, χ.map_add_eq_mul]
  ring

theorem origins_pos (χ : AddChar (ZMod n) ℂ) {S : Finset (H n d)} (hS : S.Nonempty) :
    0 < correlation S 0 ∧ 0 < spectrum χ S 0 := by
  rw [(origins χ S).1, (origins χ S).2]
  have h : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  exact ⟨h, pow_pos h _⟩

#print axioms grouped_forward
#print axioms grouped_inverse
#print axioms origins_pos

end Sharpness.Motif
