import LowTop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Integer checks for polynomial inequalities.  A code consists of one
evaluation at powers of two, a bound on coefficient mass and a degree bound.
The witness used for the proof is a finite expansion with repetitions. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
open Finset
namespace Sharpness.Packing.CdLS
open Li.Pack

structure Code where
  z : ℤ
  mass : ℕ
  deg : ℕ

def cst (a : ℤ) : Code := ⟨a,a.natAbs,0⟩

instance : Add Code := ⟨fun x y => ⟨x.z+y.z,x.mass+y.mass,max x.deg y.deg⟩⟩
instance : Neg Code := ⟨fun x => ⟨-x.z,x.mass,x.deg⟩⟩
instance : Sub Code := ⟨fun x y => x + -y⟩
instance : Mul Code := ⟨fun x y => ⟨x.z*y.z,x.mass*y.mass,x.deg+y.deg⟩⟩

def X (w n i : ℕ) : Code := ⟨↑(place w (n^i)),1,1⟩

variable {d w n : ℕ} {v : Fin d → ℝ} {p q : Code} {a b : ℝ}
def enc (n : ℕ) (e : Fin d → ℕ) : ℕ := ∑ j, e j * n^j.val
noncomputable def mon (v : Fin d → ℝ) (e : Fin d → ℕ) : ℝ := ∏ j, v j ^ e j

def Good (w n : ℕ) (v : Fin d → ℝ) (p : Code) (a : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℤ) (e : ι → Fin d → ℕ),
    (∀ i, ∑ j, e i j ≤ p.deg) ∧ (∑ i, (c i).natAbs) ≤ p.mass ∧
    p.z = ∑ i, c i * ↑(place w (enc n (e i))) ∧
    a = ∑ i, (c i:ℝ) * mon v (e i)

theorem good_cst (t : ℤ) : Good w n v (cst t) (t:ℝ) := by
  refine ⟨Unit,inferInstance,fun _ => t,fun _ _ => 0,?_⟩
  simp [cst,enc,mon,place_pow]

theorem good_var (i : Fin d) : Good w n v (X w n i.val) (v i) := by
  refine ⟨Unit,inferInstance,fun _ => (1:ℤ),fun _ j => if i=j then 1 else 0,?_⟩
  simp [enc,mon,X,ite_mul]

theorem Good.add (h : Good w n v p a) (g : Good w n v q b) : Good w n v (p+q) (a+b) := by
  obtain ⟨α,hα,c,e,he,hc,hz,ha⟩ := h
  obtain ⟨β,hβ,t,u,hu,ht,hy,hb⟩ := g
  refine ⟨α ⊕ β,inferInstance,Sum.elim c t,Sum.elim e u,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact (he i).trans (le_max_left _ _)
    · exact (hu i).trans (le_max_right _ _)
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add hc ht
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) hz hy
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) ha hb

theorem Good.neg (h : Good w n v p a) : Good w n v (-p) (-a) := by
  obtain ⟨α,hα,c,e,he,hc,hz,ha⟩ := h
  refine ⟨α,hα,fun i => -c i,e,he,?_,?_,?_⟩
  · simp only [Int.natAbs_neg]
    exact hc
  · change -p.z = _
    simp only [neg_mul,sum_neg_distrib,hz]
  · simp only [Int.cast_neg,neg_mul,sum_neg_distrib,ha]

theorem Good.sub (h : Good w n v p a) (g : Good w n v q b) : Good w n v (p-q) (a-b) :=
  sub_eq_add_neg a b ▸ h.add g.neg

theorem Good.mul (h : Good w n v p a) (g : Good w n v q b) : Good w n v (p*q) (a*b) := by
  obtain ⟨α,hα,c,e,he,hc,hz,ha⟩ := h
  obtain ⟨β,hβ,t,u,hu,ht,hy,hb⟩ := g
  refine ⟨α × β,inferInstance,fun i => c i.1 * t i.2,fun i j => e i.1 j + u i.2 j,?_,?_,?_,?_⟩
  · intro i
    rw [sum_add_distrib]
    exact Nat.add_le_add (he i.1) (hu i.2)
  · simp only [Fintype.sum_prod_type,Int.natAbs_mul,← mul_sum,← sum_mul]
    exact Nat.mul_le_mul hc ht
  · change p.z * q.z = _
    rw [hz,hy,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [enc,add_mul,sum_add_distrib,place_pow,pow_add,Nat.cast_mul]
    exact mul_mul_mul_comm _ _ _ _
  · rw [ha,hb,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [mon,pow_add,prod_mul_distrib,Int.cast_mul]
    exact mul_mul_mul_comm _ _ _ _

#print axioms good_var
#print axioms Good.mul
end Sharpness.Packing.CdLS
