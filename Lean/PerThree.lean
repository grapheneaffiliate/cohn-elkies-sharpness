import PerPair
import Mathlib.FieldTheory.ChevalleyWarning

/-! Every ternary quadratic form has a nontrivial zero over the prime field, including characteristic two. -/
set_option autoImplicit false
set_option maxHeartbeats 195000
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

open MvPolynomial in
theorem ternary_mod (p : ℕ) [Fact p.Prime] (a b c l m n : ℤ) :
    ∃ i j k : ℤ, (¬(p:ℤ) ∣ i ∨ ¬(p:ℤ) ∣ j ∨ ¬(p:ℤ) ∣ k) ∧
      (p:ℤ) ∣ (a*i^2+b*j^2+c*k^2+l*i*j+m*i*k+n*j*k) := by
  let A := MvPolynomial (Fin 3) (ZMod p)
  let term (z : ℤ) (i j : Fin 3) : A :=
    C (z : ZMod p) * MvPolynomial.X i * MvPolynomial.X j
  let F := term a 0 0 + term b 1 1 + term c 2 2 + term l 0 1 + term m 0 2 + term n 1 2
  have ht (z : ℤ) (i j : Fin 3) : totalDegree (term z i j) ≤ 2 := by
    refine le_trans (totalDegree_mul _ _) ?_
    apply le_trans (Nat.add_le_add_right (totalDegree_mul _ _) _)
    simp only [totalDegree_X,totalDegree_C,zero_add,le_refl]
  have hd : totalDegree F < Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    apply Nat.lt_succ_of_le
    have hadd {x y : A} (hx : totalDegree x ≤ 2) (hy : totalDegree y ≤ 2) :
        totalDegree (x+y) ≤ 2 :=
      (totalDegree_add _ _).trans (max_le hx hy)
    exact hadd (hadd (hadd (hadd (hadd (ht a 0 0) (ht b 1 1)) (ht c 2 2))
      (ht l 0 1)) (ht m 0 2)) (ht n 1 2)
  have hv := char_dvd_card_solutions p hd
  have h0 : eval (0 : Fin 3 → ZMod p) F = 0 := by simp [F,term]
  have hx : ∃ x : Fin 3 → ZMod p, eval x F = 0 ∧ x ≠ 0 := by
    by_contra! h
    let T := {x : Fin 3 → ZMod p // eval x F = 0}
    let _ : Unique T := ⟨⟨⟨0,h0⟩⟩,fun u => Subtype.ext (h u u.property)⟩
    have hc : Fintype.card T = 1 := Fintype.card_unique
    exact (Fact.out : p.Prime).not_dvd_one (hc ▸ hv)
  obtain ⟨x,hx,hn⟩ := hx
  refine ⟨(x 0).val,(x 1).val,(x 2).val,?_,?_⟩
  · simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_natCast,ZMod.natCast_zmod_val]
    by_contra! he
    apply hn
    funext i
    fin_cases i <;> simp [he]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  simpa only [F,term,map_add,map_mul,eval_C,eval_X,pow_two,mul_assoc] using hx

#print axioms ternary_mod
end Sharpness.Packing.Periodic
