import Mathlib.Data.List.Basic

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12288
namespace Sharpness.Mellin.Mirror

/-- Coefficients of (a+bX) P + r in increasing order. -/
def push (a b : ℕ) : List ℕ → ℕ → List ℕ
  | [], r => [r]
  | t::s, r => (a*t+r)::push a b s (b*t)

/-- A block contributes two factors, at offsets 1 and 5 in half-units. -/
def layer (h i j : ℕ) (left : Bool) (l : List ℕ) : List ℕ :=
  let a := (i*h+2*j)^2
  let b := ((i+2)*h+2*j)^2
  push (a*b) ((if left then b else a)*(2*h)^2) l 0

def assemble (h : ℕ) (left : Bool) : ℕ → List ℕ
  | 0 => [1]
  | j+1 => layer h 5 j left (layer h 1 j left (assemble h left j))

def finish (a b : ℕ) (l : List ℕ) : ℕ → List ℕ
  | 0 => l
  | u+1 => push a b (finish a b l u) 0

def ordered : List ℕ → List ℕ → Bool
  | [], [] => true
  | x::s, y::t => decide (x ≤ y) && ordered s t
  | _, _ => false

def checkShape (h p q : ℕ) : Bool :=
  ordered (finish (74*q) (74*p) (assemble h false h) 10)
     (finish (74*q) q (assemble h true h) 10)

theorem shape20 : checkShape 20 41 50 = true := by decide +kernel
theorem shape28 : checkShape 28 3 1 = true := by decide +kernel
theorem shape48 : checkShape 48 11 2 = true := by decide +kernel

#print axioms shape20
#print axioms shape28
#print axioms shape48

end Sharpness.Mellin.Mirror
