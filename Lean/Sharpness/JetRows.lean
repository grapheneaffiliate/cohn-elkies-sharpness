import Sharpness.WeightReduction
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Coefficients for the two lists in Section 7

An integer term specifies a multiple of E₂^a E₄^b E₆^c. We keep the full
series and the full formal partial derivative, evaluated by finite sums.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace Sharpness.JetRank

abbrev Series := ℕ → ℤ
abbrev Row := ℕ → ℤ × ℤ

structure Term where
  z : ℤ
  a : ℕ
  b : ℕ
  c : ℕ

def mul (f g : Series) (n : ℕ) : ℤ :=
  ((List.range (n+1)).map fun i => f i * g (n-i)).sum

def pow (f : Series) : ℕ → Series
  | 0 => fun n => if n = 0 then 1 else 0
  | k+1 => mul f (pow f k)

def eisenstein (s : ℕ) (factor : ℤ) : Series
  | 0 => 1
  | n+1 => factor * ((List.range (n+2)).map fun d =>
      if 0 < d ∧ (n+1) % d = 0 then (d:ℤ)^s else 0).sum

def e2 := eisenstein 1 (-24)
def e4 := eisenstein 3 240
def e6 := eisenstein 5 (-504)

def term (u : Term) (i : ℕ) : ℤ × ℤ :=
  let p := mul (pow e4 u.b) (pow e6 u.c)
  (u.z * mul (pow e2 u.a) p i, u.z * u.a * mul (pow e2 (u.a-1)) p i)

def combine (p : List Term) (i : ℕ) : ℤ × ℤ :=
  (p.map fun u => term u i).sum

def Valid (k n : ℕ) (p : List Term) : Prop :=
  ∀ u ∈ p, u.a ≤ 2 ∧ 12*n + 2*u.a + 4*u.b + 6*u.c = k+2

def Leading (i : ℕ) (der : Bool) (q : Row) : Prop :=
  (∀ j : Fin i, q j.val = 0) ∧
  if der then (q i).1 = 0 ∧ (q i).2 ≠ 0 else (q i).1 ≠ 0

def Certified (k i : ℕ) (der : Bool) (p : List Term) : Prop :=
  Valid k 0 p ∧ Leading i der (combine p)

instance (k i : ℕ) (der : Bool) (p : List Term) : Decidable (Certified k i der p) := by
  unfold Certified Valid Leading
  infer_instance

/-- The last position uses only the value, since the derivative list
ends one place earlier. The tables are constructive witnesses. -/
def Table (k l : ℕ) (v d : List (List Term)) : Prop :=
  (∀ j : Fin (l+1), Certified k j.val false (v.getD j.val [])) ∧
  (∀ j : Fin l, Certified k j.val true (d.getD j.val []))

instance (k l : ℕ) (v d : List (List Term)) : Decidable (Table k l v d) := by
  unfold Table
  infer_instance

theorem table8 : Table 8 1
    [[⟨1,0,1,1⟩],
     [⟨1,0,1,1⟩, ⟨-2,1,2,0⟩, ⟨1,2,0,1⟩]]
    [[⟨-1,0,1,1⟩, ⟨1,1,2,0⟩]] := by decide +kernel

theorem table16 : Table 16 2
    [[⟨1,0,0,3⟩],
     [⟨-1,0,0,3⟩, ⟨1,0,3,1⟩],
     [⟨1,0,0,3⟩, ⟨5,0,3,1⟩, ⟨-7,1,1,2⟩, ⟨-5,1,4,0⟩, ⟨6,2,2,1⟩]]
    [[⟨-1,0,0,3⟩, ⟨1,1,1,2⟩],
     [⟨1,0,0,3⟩, ⟨-2,1,1,2⟩, ⟨1,2,2,1⟩]] := by decide +kernel

theorem table24 : Table 24 3
    [[⟨1,0,2,3⟩],
     [⟨-1,0,2,3⟩, ⟨1,0,5,1⟩],
     [⟨1,1,0,4⟩, ⟨-2,1,3,2⟩, ⟨1,1,6,0⟩],
     [⟨133,0,2,3⟩, ⟨155,0,5,1⟩, ⟨-35,1,0,4⟩, ⟨-436,1,3,2⟩, ⟨-105,1,6,0⟩,
      ⟨85,2,1,3⟩, ⟨203,2,4,1⟩]]
    [[⟨-1,0,2,3⟩, ⟨1,1,0,4⟩],
     [⟨1,0,2,3⟩, ⟨-1,0,5,1⟩, ⟨-1,1,0,4⟩, ⟨1,1,3,2⟩],
     [⟨24,0,2,3⟩, ⟨120,0,5,1⟩, ⟨25,1,0,4⟩, ⟨-218,1,3,2⟩, ⟨-95,1,6,0⟩,
      ⟨144,2,4,1⟩]] := by decide +kernel

theorem table12short : Table 12 1
    [[⟨1,0,2,1⟩], [⟨-1,1,0,2⟩, ⟨1,1,3,0⟩]]
    [[⟨-1,0,2,1⟩, ⟨1,1,0,2⟩]] := by decide +kernel

theorem has_table (k : ℕ) (h : WeightReduction.terminal k) :
    ∃ v d, Table k (k/12+1) v d := by
  rcases h with rfl | rfl | rfl
  · exact ⟨_, _, table8⟩
  · exact ⟨_, _, table16⟩
  · exact ⟨_, _, table24⟩

#print axioms table8
#print axioms table16
#print axioms table24
#print axioms table12short
#print axioms has_table

end Sharpness.JetRank
