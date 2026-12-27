import CryDiscrete

/-! No nontrivial linear isometry has all powers in a fixed small neighborhood. -/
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

theorem pow_sub (O : Orth d) (n : ℕ) (x y : Space d) :
    O^[n] (x-y) = O^[n] x - O^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_sub,
      Function.iterate_succ_apply' O n x,Function.iterate_succ_apply' O n y]

theorem pow_norm (O : Orth d) (n : ℕ) (x : Space d) : ‖O^[n] x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',O.norm_map,ih]

theorem no_small_powers (h : ∀ (n : ℕ) (x : Space d), ‖O^[n] x - x‖ ≤ (1/2)*‖x‖) :
    Trivial O := by
  intro x
  let F (n : ℕ) : ℝ := ‖O^[n] x - x‖
  have hb : BddAbove (Set.range F) := by
    refine ⟨1/2*‖x‖,?_⟩
    rintro _ ⟨n,rfl⟩
    exact h n x
  have hd (n : ℕ) : (3/2) * F n ≤ F (n+n) := by
    let v := O^[n] x-x
    have he : v+v = (O^[n+n] x-x) + -(O^[n] v-v) := by
      unfold v
      rw [Function.iterate_add_apply,pow_sub]
      abel
    have hn := norm_add_le (O^[n+n] x-x) (-(O^[n] v-v))
    rw [← he,norm_neg,show v+v = (2:ℝ) • v by rw [two_smul],norm_smul,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)] at hn
    change 3/2*‖v‖ ≤ ‖O^[n+n] x-x‖
    linarith only [hn,h n v]
  have hi : (⨆ n, F n) ≤ 2/3 * (⨆ n, F n) := by
    apply ciSup_le
    intro n
    linarith only [hd n,le_ciSup hb (n+n)]
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  change F 1 ≤ 0
  linarith only [hi,le_ciSup hb 1]

theorem central_formula (h : ∀ x, O (U (V x)) = V (U x)) (hc : Function.Commute ⇑V ⇑O)
    (n : ℕ) (x : Space d) : O^[n] (U (V^[n] x)) = V^[n] (U x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' V n x,Function.iterate_succ_apply O,h,
      ← hc.iterate_right n _,ih,Function.iterate_succ_apply']

theorem central_trivial (h : ∀ x, O (U (V x)) = V (U x)) (hc : Function.Commute ⇑V ⇑O)
    (hu : Tilt U (1/16)) : Trivial O := by
  apply no_small_powers
  intro n y
  obtain ⟨x,rfl⟩ := V.surjective.iterate n y
  have hb := norm_sub_le (O^[n] (V^[n] x) - O^[n] (U (V^[n] x)))
    (V^[n] x - O^[n] (U (V^[n] x)))
  rw [sub_sub_sub_cancel_right,← pow_sub,pow_norm,central_formula h hc,
    ← pow_sub,pow_norm,norm_sub_rev (V^[n] x),norm_sub_rev x] at hb
  have hj := hu (V^[n] x)
  rw [pow_norm] at hj ⊢
  linarith only [hb,hj,hu x,norm_nonneg x]

#print axioms no_small_powers
#print axioms central_trivial
end Sharpness.Packing.Horizon.Crystal
