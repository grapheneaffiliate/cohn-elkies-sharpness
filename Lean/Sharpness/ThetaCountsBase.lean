import Sharpness.ThetaFour
import Sharpness.Asym

/-! Squared norms and integer characters for four-dimensional blocks. -/

set_option autoImplicit false
namespace Sharpness.ThetaFour
noncomputable section

def doubleShift (x : Z4) : Z4 := fun i => 2*x i + 1

def blockWeight (b : Bool) (x : Z4) : ℕ :=
  if b then (sq (doubleShift x) / 4).toNat else (sq x).toNat

def blockSign (b : Bool) (x : Z4) : ℝ :=
  if b then (-1:ℝ) ^ (∑ j, x j) else 1

variable {h : ℕ}

def weight (s : Fin h → Bool) (x : Fin h → Z4) : ℕ :=
  ∑ i, blockWeight (s i) (x i)

def sign (s : Fin h → Bool) (x : Fin h → Z4) : ℝ :=
  ∏ i, blockSign (s i) (x i)

theorem sq_nonnegative (x : Z4) : 0 ≤ sq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem blockWeight_false (x : Z4) : (blockWeight false x : ℤ) = sq x := by
  change ((sq x).toNat : ℤ) = sq x
  exact Int.toNat_of_nonneg (sq_nonnegative x)

theorem doubleShift_odd (x : Z4) (i : Fin 4) : Odd (doubleShift x i) :=
  ⟨x i,rfl⟩

theorem blockWeight_true (x : Z4) : 4 * (blockWeight true x : ℤ) = sq (doubleShift x) := by
  obtain ⟨y,b,_,hy⟩ := doubled_surjective (doubleShift_odd x)
  change 4 * (((sq (doubleShift x) / 4).toNat) : ℤ) = sq (doubleShift x)
  rw [← hy,doubled_sq]
  have := sq_nonnegative y
  omega

#print axioms blockWeight_true
#print axioms blockWeight_false
end
end Sharpness.ThetaFour
