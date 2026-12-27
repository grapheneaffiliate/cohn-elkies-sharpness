import Mathlib.Data.Nat.Basic

namespace Sharpness.WeightReduction

def terminal (k0 : Nat) : Prop := k0 = 8 ∨ k0 = 16 ∨ k0 = 24

def rowWeights (k n : Nat) : Prop :=
  (∃ a b : Nat, k - 12*n = 4*a + 6*b) ∧
  (∃ a b : Nat, k+2 - 12*n = 4*a + 6*b)

def reduction (k k0 t : Nat) : Prop :=
  terminal k0 ∧ k = k0 + 12*t ∧
  k/12+1 = k0/12+1+t ∧
  ∀ n : Nat, n<t → rowWeights k n

/-- Every shift preceding a terminal weight admits both normalized row weights.
The witnesses use a power of E₄, and a power of E₄ times E₆. -/
theorem shiftedRows (k k0 t n : Nat) (hb : terminal k0)
    (hk : k = k0 + 12*t) (hn : n<t) : rowWeights k n := by
  unfold terminal at hb
  unfold rowWeights
  constructor
  · refine ⟨(k-12*n)/4, 0, ?_⟩
    omega
  · refine ⟨(k-12*n-4)/4, 1, ?_⟩
    omega

theorem family (k k0 t : Nat) (hb : terminal k0)
    (hk : k = k0+12*t) : reduction k k0 t := by
  refine ⟨hb, hk, ?_, ?_⟩
  · omega
  · intro n hn
    exact shiftedRows k k0 t n hb hk hn

/-- All positive weights divisible by four use either an exceptional
weight or one of the three terminal rank checks. -/
theorem allWeights (k : Nat) (hp : 0<k) (hm : k%4=0) :
    k=4 ∨ k=12 ∨ ∃ k0 t : Nat, reduction k k0 t := by
  by_cases h4 : k=4
  · exact Or.inl h4
  by_cases h12 : k=12
  · exact Or.inr (Or.inl h12)
  right
  right
  by_cases h8 : k%12=8
  · refine ⟨8, (k-8)/12, family _ _ _ ?_ ?_⟩
    · unfold terminal; omega
    · omega
  by_cases h16 : k%12=4
  · refine ⟨16, (k-16)/12, family _ _ _ ?_ ?_⟩
    · unfold terminal; omega
    · omega
  · refine ⟨24, (k-24)/12, family _ _ _ ?_ ?_⟩
    · unfold terminal; omega
    · omega

/-- At d≥1000 the explicit Mellin radius squared is strictly
above twice the extremal modular minimum bound. -/
theorem strictSeam (d : Nat) (hd : 1000≤d) :
    1000*(d/24+1) < 43*d := by
  omega

theorem witness8 : reduction 20 8 1 := family 20 8 1 (Or.inl rfl) rfl
theorem witness16 : reduction 28 16 1 := family 28 16 1 (Or.inr (Or.inl rfl)) rfl
theorem witness24 : reduction 36 24 1 := family 36 24 1 (Or.inr (Or.inr rfl)) rfl

theorem seamWitness : 1000*(1000/24+1:Nat) < 43*1000 := by decide

theorem negativeControl : ¬ (1000*(1000/24+1:Nat) < 42*1000) := by decide

#print axioms shiftedRows
#print axioms family
#print axioms allWeights
#print axioms strictSeam
#print axioms witness8
#print axioms witness16
#print axioms witness24
#print axioms seamWitness
#print axioms negativeControl

end Sharpness.WeightReduction
