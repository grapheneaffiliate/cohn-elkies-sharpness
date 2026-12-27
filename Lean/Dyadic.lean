import Lean

namespace Sharpness.Dyadic

/-- Five coordinates. All witnesses below use only 0, 1, and 2. -/
structure Vec where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  deriving DecidableEq, Repr

def correction (s : Nat) : Nat := if s % 8 = 0 then 0 else 2

def witness (a b c d e : Nat) : Vec :=
  if (a+b)%4 = 0 then ⟨1,1,correction (a+b),0,0⟩
  else if (a+c)%4 = 0 then ⟨1,correction (a+c),1,0,0⟩
  else if d%2 = 0 then ⟨1,1,correction (a+b+d),1,0⟩
  else if e%2 = 0 then ⟨1,1,correction (a+b+e),0,1⟩
  else if (a+d)%4 = 0 then ⟨1,0,correction (a+d),1,0⟩
  else ⟨1,1,1,1,correction (a+b+c+d)⟩

def good (a b c d e : Nat) (v : Vec) : Prop :=
  v.x0 < 8 ∧ v.x1 < 8 ∧ v.x2 < 8 ∧ v.x3 < 8 ∧ v.x4 < 8 ∧
  (a*v.x0^2 + b*v.x1^2 + c*v.x2^2 + d*v.x3^2 + e*v.x4^2)%8 = 0 ∧
  (2*a*v.x0)%4 = 2

/-- Normalize by permuting any three unit slots to the front.
    The two remaining normalized coefficients are nonzero mod 4.
    The proof covers arbitrary natural representatives, rather than
    relying on a finite array of successful searches. -/
theorem ordered (a b c d e : Nat)
    (ha : a%2 = 1) (hb : b%2 = 1) (hc : c%2 = 1)
    (hd : d%4 ≠ 0) (he : e%4 ≠ 0) :
    good a b c d e (witness a b c d e) := by
  unfold witness
  split <;> try split <;> try split <;> try split <;> try split
  all_goals unfold correction
  all_goals split
  all_goals simp [good, Nat.pow_succ] <;> omega

theorem exists_ordered (a b c d e : Nat)
    (ha : a%2 = 1) (hb : b%2 = 1) (hc : c%2 = 1)
    (hd : d%4 ≠ 0) (he : e%4 ≠ 0) :
    ∃ v, good a b c d e v :=
  ⟨witness a b c d e, ordered a b c d e ha hb hc hd he⟩

theorem concrete : good 1 1 1 1 1 ⟨1,1,1,1,2⟩ := by unfold good; decide

theorem negativeControl : ¬ good 1 1 1 1 1 ⟨1,1,1,1,0⟩ := by unfold good; decide

#print axioms ordered
#print axioms exists_ordered
#print axioms concrete
#print axioms negativeControl

end Sharpness.Dyadic
