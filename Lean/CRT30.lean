import Std
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace CRT30

def slots (S C j mask : Nat) : List Nat :=
  (List.range C).map (fun i => (2*S*i + C*j*((mask / (2^i)) % 2)) % (2*S*C))

def cycDist (M x y : Nat) : Nat :=
  let r := (y + M - x) % M
  if r = 0 then M else r

def slotGap (M x : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun y => cycDist M x y)).foldl Nat.min M

def gap (S C j mask : Nat) : Nat :=
  let xs := slots S C j mask
  (xs.map (fun x => slotGap (2*S*C) x xs)).foldl Nat.max 0

def worst (S C j : Nat) : Nat :=
  ((List.range (2^C)).map (fun mask => gap S C j mask)).foldl Nat.max 0

def bounds (S C : Nat) : List Nat :=
  (List.range (S+1)).map (fun j => worst S C j)

theorem bounds35 : bounds 3 5 = [6,11,16,18] := by decide
theorem bounds53 : bounds 5 3 = [10,13,16,19,20,20] := by decide

def bound35 (j : Nat) : Nat := match j with
  | 0 => 6 | 1 => 11 | 2 => 16 | _ => 18

def bound53 (j : Nat) : Nat := match j with
  | 0 => 10 | 1 => 13 | 2 => 16 | 3 => 19 | _ => 20

def allWithin (S C : Nat) (b : Nat → Nat) : Bool :=
  (List.range (S+1)).all (fun j => (List.range (2^C)).all (fun m => decide (gap S C j m ≤ b j)))

theorem exhaustive35 : allWithin 3 5 bound35 = true := by decide
theorem exhaustive53 : allWithin 5 3 bound53 = true := by decide

theorem support_cases (s3 s5 : Bool) :
  (s3 = false ∧ s5 = false) ∨
  (s3 = true ∧ s5 = false) ∨
  (s3 = false ∧ s5 = true) ∨
  (s3 = true ∧ s5 = true) := by
  cases s3 <;> cases s5 <;> decide
end CRT30

#print axioms CRT30.bounds35
#print axioms CRT30.bounds53
#print axioms CRT30.exhaustive35
#print axioms CRT30.exhaustive53
#print axioms CRT30.support_cases
