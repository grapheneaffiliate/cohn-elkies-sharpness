import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Character orthogonality in the split finite coordinates

There are two distinguished coordinates and d remaining coordinates.
No Fourier expansion, group cardinality or sum formula is assumed.
-/

set_option autoImplicit false

namespace Sharpness.Motif

open Finset
open scoped ComplexConjugate

abbrev Tail (n d : ℕ) := Fin d → ZMod n
abbrev H (n d : ℕ) := ZMod n × ZMod n × Tail n d

variable {n d : ℕ} [NeZero n]

omit [NeZero n] in
def dot (z t : Tail n d) : ZMod n := ∑ i, z i * t i

omit [NeZero n] in
def pair (v u : H n d) : ZMod n :=
  v.1 * u.1 + v.2.1 * u.2.1 + dot v.2.2 u.2.2

omit [NeZero n] in
theorem pair_add_right (v u t : H n d) : pair v (u+t) = pair v u + pair v t := by
  simp only [pair, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

omit [NeZero n] in
theorem pair_sub_left (v w u : H n d) : pair (v-w) u = pair v u - pair w u := by
  simp only [pair, dot, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

omit [NeZero n] in
theorem pair_zero_left (u : H n d) : pair 0 u = 0 := by simp [pair, dot]

omit [NeZero n] in
theorem pair_zero_right (v : H n d) : pair v 0 = 0 := by simp [pair, dot]

omit [NeZero n] in
theorem separates (v : H n d) (h : ∀ u, pair v u = 0) : v = 0 := by
  have h1 : v.1 = 0 := by simpa [pair, dot] using h (1,0,0)
  have h2 : v.2.1 = 0 := by simpa [pair, dot] using h (0,1,0)
  have h3 : v.2.2 = 0 := by
    funext i
    simpa [pair, dot, mul_ite] using h (0,0,fun j => if i = j then 1 else 0)
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem card_H (n d : ℕ) [NeZero n] : Fintype.card (H n d) = n^(d+2) := by
  simp [H, Tail, ZMod.card, pow_add]
  ring

theorem orthogonality (χ : AddChar (ZMod n) ℂ) (hi : Function.Injective χ) (v : H n d) :
    ∑ u : H n d, χ (pair v u) = if v = 0 then (Fintype.card (H n d) : ℂ) else 0 := by
  classical
  by_cases hv : v = 0
  · simp [hv, pair_zero_left]
  rw [ite_eq_right hv]
  obtain ⟨t, ht⟩ := not_forall.mp (mt (separates v) hv)
  have hne : χ (pair v t) ≠ 1 := fun he => ht (hi (he.trans χ.map_zero_eq_one.symm))
  let s := ∑ u : H n d, χ (pair v u)
  have hsum : χ (pair v t) * s = 1 * s := by
    rw [one_mul]
    dsimp [s]
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun u => by
      simp only [Equiv.coe_addLeft, pair_add_right, χ.map_add_eq_mul])
  by_contra h
  exact hne (mul_right_cancel₀ h hsum)

#print axioms pair_add_right
#print axioms pair_sub_left
#print axioms pair_zero_left
#print axioms pair_zero_right
#print axioms separates
#print axioms card_H
#print axioms orthogonality

end Sharpness.Motif
