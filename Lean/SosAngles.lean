import SosProject
import SosBlock

/-! The integer coefficient condition for an angular term. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Sharpness.Packing.CdLS
open Finset

def ent (r : Row) (j : ℕ) := (r[j]?).getD 0

def uInt (d i m : ℕ) : ℤ := 2 * i * ((d:ℤ)+2*i+2*m-2)
def vInt (m : ℕ) : ℤ := m * ((m:ℤ)-1)
def angleOk (d k : ℕ) (r : Row) : Bool :=
  decide (0 < ent r 0) && (List.range (k/2)).all fun j =>
    (ent r j * vInt (k-2*j) + ent r (j+1) * uInt d (j+1) (k-2*(j+1)) == 0)

theorem angle_spec {d k : ℕ} {r : Row} (h : angleOk d k r = true) :
    harmonic d k (fun j => (ent r j:ℝ)) ∧ 0 < (ent r 0:ℝ) := by
  simp only [angleOk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq] at h
  refine ⟨fun j hj => ?_,by exact_mod_cast h.1⟩
  have hh := congrArg (Int.cast (R:=ℝ)) (h.2 j hj)
  simp only [vInt,uInt,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,
    Int.cast_ofNat,Int.cast_one,Int.cast_zero] at hh
  exact hh

section
variable {R : Type} [Mul R] [Add R]
def rpow (η : ℤ → R) (x : R) : ℕ → R
  | 0 => η 1
  | n+1 => rpow η x n * x
def runSum (η : ℤ → R) (f : ℕ → R) : ℕ → R
  | 0 => η 0
  | n+1 => runSum η f n + f n
def angular (η : ℤ → R) (k : ℕ) (r : Row) (x y t : R) :=
  runSum η (fun j => η (ent r j) * (rpow η (x*y) j * rpow η t (k-2*j))) (k/2+1)
end

variable {d w n : ℕ} {v : Fin d → ℝ} {p q s : Code} {a b c : ℝ}

theorem Good.rpow (h : Good w n v p a) (k : ℕ) :
    Good w n v (rpow cst p k) (rpow iR a k) := by
  induction k with
  | zero => exact good_cst 1
  | succ k ih => exact ih.mul h

theorem good_runSum {f : ℕ → Code} {g : ℕ → ℝ} (h : ∀ j, Good w n v (f j) (g j)) (k : ℕ) :
    Good w n v (runSum cst f k) (runSum iR g k) := by
  induction k with
  | zero => exact good_cst 0
  | succ k ih => exact ih.add (h k)

theorem good_angular (k : ℕ) (r : Row) (hx : Good w n v p a) (hy : Good w n v q b)
    (ht : Good w n v s c) :
    Good w n v (angular cst k r p q s) (angular iR k r a b c) :=
  good_runSum (fun j => (good_cst _).mul (((hx.mul hy).rpow j).mul (ht.rpow (k-2*j)))) _

theorem real_rpow (a : ℝ) (k : ℕ) : rpow iR a k = a^k := by
  induction k with
  | zero => simp [iR,rpow]
  | succ k ih => rw [rpow,ih,pow_succ]

theorem real_runSum (f : ℕ → ℝ) (k : ℕ) : runSum iR f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [iR,runSum]
  | succ k ih => rw [runSum,ih,sum_range_succ]

theorem real_angular (k : ℕ) (r : Row) (x y : Vec d) :
    angular iR k r (size x) (size y) (dot x y) =
    kernel k (fun j => (ent r j:ℝ)) y x := by
  simp only [angular,real_runSum,real_rpow,kernel,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    direction,iR]

#print axioms angle_spec
#print axioms real_angular
#print axioms good_angular
end Sharpness.Packing.CdLS
