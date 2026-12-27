import SosCore
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Decode the signed digits of a bounded polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Finset
namespace Sharpness.Packing.CdLS
open Li.Pack

variable {d n w : ℕ} {v : Fin d → ℝ} {p : Code} {a : ℝ}

theorem Good.decode (h : Good w n v p a) (hd : p.deg < n) :
    ∃ f : Grid n d → ℤ, (∀ x, |f x| ≤ p.mass) ∧
    (∀ x, p.deg < ∑ j, (x j).val → f x = 0) ∧
    p.z = ipack w f ∧ a = ∑ x, (f x:ℝ) * mon v (fun j => (x j).val) := by
  classical
  obtain ⟨α,hα,c,e,he,hc,hz,ha⟩ := h
  have hl (i : α) (j : Fin d) : e i j < n :=
    lt_of_le_of_lt ((single_le_sum (f:=e i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (he i)) hd
  let ix (i : α) : Grid n d := fun j => ⟨e i j,hl i j⟩
  let f (x : Grid n d) := ∑ i, if ix i = x then c i else 0
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ i, |c i| ≤ (p.mass:ℤ) := by
      simpa only [Nat.cast_sum,Int.natCast_natAbs] using (Int.ofNat_le.mpr hc)
    refine le_trans (sum_le_sum ?_) this
    intro i _
    split <;> simp
  · intro x hx
    apply sum_eq_zero
    intro i _
    refine ite_eq_right fun h => ?_
    subst x
    exact (not_lt_of_ge (he i)) hx
  · rw [hz,ipack]
    simp only [f,sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun x i =>
      if ix i = x then c i * ↑(place w (finFunctionFinEquiv x)) else (0:ℤ))]
    simp [ix,enc]
  · rw [ha]
    symm
    simp only [f,Int.cast_sum,Int.cast_ite,Int.cast_zero,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp [ix]

def lowerCheck (w n d k : ℕ) (p : Code) : Bool :=
  let R := rep w (n^d)
  let T := half w * R
  (0 < w) && (p.deg < n) && (p.mass + k < half w) &&
    (((p.z + ↑((half w+k)*R)).toNat &&& T) == T)

theorem lowerCheck_spec {k : ℕ} (hc : lowerCheck w n d k p = true)
    {f : Grid n d → ℤ} (hf : ∀ x, |f x| ≤ p.mass) (hz : p.z = ipack w f) (x : Grid n d) :
    -(k:ℤ) ≤ f x := by
  simp only [lowerCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨hw,_⟩,hm⟩,hc⟩ := hc
  let g (y : Grid n d) := f y + (k:ℤ)
  have hs : ∀ y, 0 ≤ g y + (↑(half w - 0):ℤ) ∧ g y + (↑(half w - 0):ℤ) < (2^w:ℕ) := by
    intro y
    have hb := abs_le.mp (hf y)
    have := split_base hw
    unfold g
    omega
  have hh : ipack w g = ipack w f + (k:ℤ)*↑(rep w (n^d)) := by
    exact ipack_offset hw f k
  suffices (0:ℤ) ≤ g x by unfold g at this;omega
  refine top_ok hw hs (Nat.zero_le _) ?_ x
  rw [hh,← hz,Nat.sub_zero,Nat.cast_mul,add_assoc,← add_mul,add_comm (k:ℤ)]
  simpa only [Nat.cast_mul,Nat.cast_add] using hc

#print axioms Good.decode
#print axioms lowerCheck_spec
end Sharpness.Packing.CdLS
