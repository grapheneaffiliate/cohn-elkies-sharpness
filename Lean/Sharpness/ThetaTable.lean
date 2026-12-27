import Sharpness.ThetaFinite

/-! Exact short prefixes of real power series, checked by integer arithmetic.
Intermediate tables are supplied by the witness. Each relation defining
a table is checked at every index, including both endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Sharpness.Tables
open PowerSeries
local notation "S" => PowerSeries ℝ
abbrev Row := List ℤ
def el (r : Row) (j : ℕ) := r[j]?.getD 0

def Fits (N : ℕ) (F : S) (r : Row) : Prop :=
  ∀ j ≤ N, F.coeff j = (el r j : ℝ)

def check (N : ℕ) (r : Row) (f : ℕ → ℤ) : Bool :=
  (List.range (N+1)).all (fun j => el r j == f j)

def partialSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => partialSum f k + f k

def conv (r s : Row) (j : ℕ) : ℤ :=
  partialSum (fun i => el r i * el s (j-i)) (j+1)

variable {N : ℕ} {r s t : Row} {F G : S}

theorem checked {f : ℕ → ℤ} (h : check N r f = true) (j : ℕ) (hj : j ≤ N) :
    el r j = f j :=
  eq_of_beq (List.all_eq_true.mp h j (List.mem_range.mpr (by omega)))

theorem partialSum_eq (f : ℕ → ℤ) (k : ℕ) :
    partialSum f k = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih => rw [partialSum,ih,Finset.sum_range_succ]

theorem Fits.mul (hf : Fits N F r) (hg : Fits N G s)
    (h : check N t (conv r s) = true) : Fits N (F*G) t := by
  intro j hj
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,checked h j hj,
      conv,partialSum_eq,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  simp only [Int.cast_mul,hf i (by omega),hg (j-i) (by omega)]

theorem Fits.sq (hf : Fits N F r)
    (h : check N t (conv r r) = true) : Fits N (F^2) t := by
  rw [pow_two]
  exact hf.mul hf h

theorem Fits.combine (hf : Fits N F r) (hg : Fits N G s) (b : ℤ)
    (h : check N t (fun j => el r j + b * el s j) = true) :
    Fits N (F + (b:ℝ) • G) t := by
  intro j hj
  rw [checked h j hj,map_add,map_smul,hf j hj,hg j hj,smul_eq_mul]
  push_cast
  rfl

theorem Fits.sub (hf : Fits N F r) (hg : Fits N G s)
    (h : check N t (fun j => el r j - el s j) = true) : Fits N (F-G) t := by
  intro j hj
  rw [checked h j hj,map_sub,hf j hj,hg j hj,Int.cast_sub]

theorem Fits.parity (hf : Fits N F r) (b : ℕ)
    (h : check N t (fun j => if j%2=b then el r j else 0) = true) :
    Fits N (PowerSeries.mk fun j => if j%2=b then F.coeff j else 0) t := by
  intro j hj
  rw [checked h j hj,coeff_mk,hf j hj]
  split <;> simp

#print axioms checked
#print axioms partialSum_eq
#print axioms Fits.mul
#print axioms Fits.sq
#print axioms Fits.combine
#print axioms Fits.sub
#print axioms Fits.parity
end Sharpness.Tables
