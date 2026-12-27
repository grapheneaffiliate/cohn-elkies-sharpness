import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace Sharpness.Mellin.Mirror

def rising (a r : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => rising a r j * (a + r*j)

def pair (u k : ℕ) := rising (u*k) 2 k * rising ((u+4)*k) 2 k

def number (n p q : ℕ) : Prop :=
  (100*q*pair 3 (4*n))^2 * (2*(n/3+1)*10001*3927)^(4*n) <
    (373*p*pair 1 (4*n))^2 * (10000*1250)^(4*n) * rising (4*(4*n)) 1 (4*n)

instance (n p q : ℕ) : Decidable (number n p q) := by unfold number; infer_instance

def allBelow (p q : ℕ) : ℕ → ℕ → Prop
  | _, 0 => True
  | n, r+1 => number n p q ∧ allBelow p q (n+1) r

@[instance_reducible] def yesBelow (p q : ℕ) : (n r : ℕ) → Decidable (allBelow p q n r)
  | _, 0 => isTrue trivial
  | n, r+1 =>
    letI := yesBelow p q (n+1) r
    inferInstanceAs (Decidable (number n p q ∧ allBelow p q (n+1) r))

attribute [instance] yesBelow

theorem table₁ : number 5 41 50 := by decide +kernel
theorem table₂ : allBelow 3 1 7 2 := by decide +kernel
theorem table₃ : allBelow 3 1 10 2 := by decide +kernel
set_option maxHeartbeats 8000000 in
theorem table₄ : allBelow 11 2 12 113 := by decide +kernel

#print axioms table₁
#print axioms table₂
#print axioms table₃
#print axioms table₄

end Sharpness.Mellin.Mirror
