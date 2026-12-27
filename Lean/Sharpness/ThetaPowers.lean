import Sharpness.ThetaRowsCheck

/-! Checking an integer power table and its weighted profile. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Sharpness.Packing.Asym.FiniteWeights
open Tables ThetaParity ThetaFour

def rowAt (T : List Row) (i : ℕ) : Row := T[i]?.getD []

def powersOk (N k : ℕ) (x : Row) (T : List Row) : Bool :=
  check N (rowAt T 0) (fun j => if j=0 then 1 else 0) &&
  (List.range k).all (fun i => check N (rowAt T (i+1)) (conv (rowAt T i) x))

theorem powers_fits {N k : ℕ} {x : Row} {T : List Row} {F : PowerSeries ℝ}
    (hx : Fits N F x) (h : powersOk N k x T = true) (i : ℕ) (hi : i ≤ k) :
    Fits N (F^i) (rowAt T i) := by
  simp only [powersOk,Bool.and_eq_true] at h
  induction i with
  | zero =>
    intro j hj
    rw [pow_zero,PowerSeries.coeff_one,checked h.1 j hj]
    split <;> simp_all
  | succ i ih =>
    rw [pow_succ]
    exact (ih (by omega)).mul hx (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi))

def table (T S : List Row) (h i j : ℕ) : ℤ :=
  conv (rowAt T (h-i)) (rowAt S i) j

theorem table_eq {N k : ℕ} {T S : List Row}
    (hu : ∀ i ≤ k, Fits N (U^i) (rowAt T i))
    (hv : ∀ i ≤ k, Fits N (V^i) (rowAt S i))
    {h i j : ℕ} (hh : h ≤ k) (hi : i ≤ h) (hj : j ≤ N) :
    rows h U V i j = (table T S h i j : ℝ) := by
  rw [rows, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    table, conv, partialSum_eq, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have := Finset.mem_range.mp ha
  simp only [Int.cast_mul,hu (h-i) (by omega) a (by omega),hv i (by omega) (j-a) (by omega)]

def profileOk (T S : List Row) (h D : ℕ) (p P : Row) : Bool :=
  (List.range (h+1)).all fun j =>
    partialSum (fun i => mapZ h (el p) i * table T S h i (2*j)) (h+1) == (D:ℤ)*el P j

theorem profile_fits {N k : ℕ} {T S : List Row}
    (hu : ∀ i ≤ k, Fits N (U^i) (rowAt T i))
    (hv : ∀ i ≤ k, Fits N (V^i) (rowAt S i))
    {h D : ℕ} {p P : Row} (hh : h ≤ k) (hm : 2*h ≤ N) (hd : 0 < D)
    (hc : profileOk T S h D p P = true) (j : ℕ) (hj : j ≤ h) :
    profile h (scaled p D) (2*j) = (el P j : ℝ) := by
  have hz : partialSum (fun i => mapZ h (el p) i * table T S h i (2*j)) (h+1) =
      (D:ℤ)*el P j := eq_of_beq (List.all_eq_true.mp hc j (List.mem_range.mpr (by omega)))
  calc
    _ = (partialSum (fun i => mapZ h (el p) i * table T S h i (2*j)) (h+1) : ℝ) / D := by
        rw [profile,evaluate,partialSum_eq,Int.cast_sum,Finset.sum_div]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have := Finset.mem_range.mp hi
        rw [map_scaled,table_eq hu hv hh (i:=i) (by omega) (j:=2*j) (by omega),Int.cast_mul]
        ring
    _ = _ := by
        rw [hz,Int.cast_mul,Int.cast_natCast]
        field_simp

#print axioms powers_fits
#print axioms table_eq
#print axioms profile_fits
end Sharpness.Packing.Asym.FiniteWeights
