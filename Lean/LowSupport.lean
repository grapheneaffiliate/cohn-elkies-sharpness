import LowTop
import Mathlib.Data.Nat.ModEq

/-! Recovering the physical support, the origin and the objective value. -/
namespace Sharpness.Packing.Li.Pack
set_option autoImplicit false
set_option maxHeartbeats 900000
open Finset
variable {w n d q W A : ℕ}

theorem mass_le (w : ℕ) (f : Grid n d → ℕ) :
    box w f % (place w 1-1) ≤ ∑ x, f x := by
  have hp : 0 < 2^w := by positivity
  have hm : 2^w ≡ 1 [MOD 2^w - 1] := by
    symm
    simpa only [show 1+(2^w-1)=2^w by omega] using
      (Nat.modEq_add_modulus_iff (a:=1) (b:=1) (n:=2^w-1)).mpr (Nat.ModEq.refl _)
  have ht : box w f ≡ ∑ x, f x [MOD 2^w - 1] := by
    unfold box
    generalize (univ : Finset (Grid n d)) = s
    induction s using Finset.induction_on with
    | empty => exact Nat.ModEq.refl _
    | @insert x s hx ih =>
      rw [sum_insert hx,sum_insert hx]
      refine Nat.ModEq.add ?_ ih
      rw [place_pow]
      simpa only [one_pow,mul_one] using (hm.pow (finFunctionFinEquiv x).val).mul_left (f x)
  rw [place_one,show box w f % (2^w-1) = (∑ x, f x) % (2^w-1) from ht]
  exact Nat.mod_le _ _

theorem clear_low {B C : ℕ} (hb : 0 < B) (hc : C + A % B = A) {i : ℕ} (hi : 0 < i) :
    get B i C = get B i A := by
  have ht := Nat.mod_add_div A B
  have he : C = B * (A/B) := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [get_succ,get_succ,he,Nat.mul_div_cancel_left _ hb]

theorem cap (hw : 0 < w) (hW : 0 < W) (hB : W ≤ 2^w)
    (hc : (A &&& ((W-1) * rep w (n^d))) = A) :
    A < (2^w)^(n^d) ∧ ∀ x : Grid n d, unpack w A x < W := by
  rw [← box_repeated hw n d] at hc
  have hC (_ : Grid n d) : W-1 < 2^w := by omega
  constructor
  · conv_lhs => rw [← hc]
    exact lt_of_le_of_lt Nat.and_le_right (box_bound hC)
  intro x
  have h := congrArg (fun a => unpack w a x) hc
  simp only [unpack,get_and] at h
  change unpack w A x &&& unpack w _ x = unpack w A x at h
  rw [unpack_box hC] at h
  exact lt_of_le_of_lt (h.symm.le.trans Nat.and_le_right) (by omega)

variable [NeZero n]

theorem index_zero : (finFunctionFinEquiv (0 : Grid n d)).val = 0 := by
  simp

theorem support_spec (hw : 0 < w) (hW : 0 < W) (hB : W ≤ 2^w) (hq : q ≤ half w)
    (hn : (half w - q) + d*n^2 < 2^w) (hc : supportOk w n d q W A = true) :
    (A:ℤ) = ipack w (fun x : Grid n d => (unpack w A x : ℤ)) ∧
    unpack w A (0 : Grid n d) = W/2 ∧
    (∀ x : Grid n d, unpack w A x < W) ∧
    (∀ x : Grid n d, x ≠ 0 → unpack w A x ≠ 0 → q ≤ ∑ j, (x j).val^2) ∧
    A % (place w 1-1) ≤ ∑ x : Grid n d, unpack w A x := by
  simp only [supportOk,Bool.and_eq_true,beq_iff_eq,place_one] at hc
  obtain ⟨⟨hc,hm⟩,hs⟩ := hc
  obtain ⟨ha,hu⟩ := cap hw hW hB hc
  have hl := box_unpack ha
  refine ⟨by rw [ipack_coe,hl],by rw [unpack,index_zero,get,pow_zero,Nat.div_one,hm],hu,?_,?_⟩
  · intro x hx hp
    rw [sphere_formula hw n d q hq hn,← hm] at hs
    let g : Grid n d → ℕ := fun y => if q ≤ ∑ j, (y j).val^2 then 1 else 0
    have he : (2^w-1)*box w g = box w (fun y => (2^w-1)*g y) := by
      simp only [box,mul_sum,mul_assoc]
    have hi : 0 < (finFunctionFinEquiv x).val := by
      by_contra! h
      exact hx (finFunctionFinEquiv.injective (Fin.ext (by rw [index_zero];omega)))
    rw [he] at hs
    have ht := clear_low (by positivity) hs hi
    rw [get_and] at ht
    change unpack w A x &&& unpack w _ x = unpack w A x at ht
    have hsmall (y) : (2^w-1)*g y < 2^w := by
      have h : 0 < 2^w := by positivity
      unfold g
      split <;> simp
    rw [unpack_box hsmall] at ht
    by_contra hnq
    have hg : g x = 0 := by simp [g,hnq]
    simp [hg] at ht
    exact hp ht.symm
  · have h := mass_le w (unpack (n:=n) (d:=d) w A)
    rwa [hl] at h

#print axioms mass_le
#print axioms cap
#print axioms support_spec
end Sharpness.Packing.Li.Pack
