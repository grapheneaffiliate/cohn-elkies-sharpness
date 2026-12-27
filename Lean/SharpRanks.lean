/- Integer certificates for Section 7. Only Lean's Init, no external CAS at replay.
   A left inverse times a positive scalar proves full column rank over C. -/
import Init

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace SharpRanks

structure Jet where
  a : Int
  b : Int
  c : Int
  d : Int

def mul (x y : Jet) : Jet :=
  ⟨x.a*y.a, x.a*y.b + x.b*y.a,
   x.a*y.c + x.b*y.b + x.c*y.a,
   x.a*y.d + x.b*y.c + x.c*y.b + x.d*y.a⟩

def pow (x : Jet) : Nat → Jet
| 0 => ⟨1,0,0,0⟩
| n+1 => mul x (pow x n)

def sigma (s n : Nat) : Nat :=
  ((List.range (n+1)).map fun d =>
    if d > 0 ∧ n % d = 0 then d^s else 0).foldl Nat.add 0

def eisenstein (s : Nat) (factor : Int) : Jet :=
  ⟨1, factor*sigma s 1, factor*sigma s 2, factor*sigma s 3⟩

def e2 := eisenstein 1 (-24)
def e4 := eisenstein 3 240
def e6 := eisenstein 5 (-504)

def first (x : Jet) (n : Nat) : List Int := [x.a,x.b,x.c,x.d].take n

/-- [Q_0,...,Q_l, (∂Q)_0,...,(∂Q)_(l-1)] for Q = E₂^a E₄^b E₆^c. -/
def row (l a b c : Nat) : List Int :=
  let p := mul (pow e4 b) (pow e6 c)
  let v := first (mul (pow e2 a) p) (l+1)
  let d := first (mul (pow e2 (a-1)) p) l
  v ++ d.map (fun x => (a:Int)*x)

abbrev Mat := List (List Int)

def rows (k l : Nat) : Mat :=
  (List.range 3).flatMap fun a =>
    (List.range ((k+2)/4+1)).flatMap fun b =>
      let c := (k+2-2*a-4*b)/6
      if 2*a+4*b+6*c = k+2 then [row l a b c] else []

def dot (u v : List Int) : Int := (List.zipWith Int.mul u v).foldl Int.add 0

def entry : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j+1 => entry xs j

def col (m : Mat) (i : Nat) : List Int := m.map fun r => entry r i

def prod (n : Nat) (a b : Mat) : Mat :=
  a.map fun r => (List.range n).map fun i => dot r (col b i)

def diagonal (n : Nat) (s : Int) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j => if i=j then s else 0

def square (n : Nat) (a : Mat) : Bool :=
  a.length == n && a.all fun r => r.length == n

def certificate (n : Nat) (a b : Mat) (s : Int) : Prop :=
  square n a = true ∧ square n b = true ∧ 0 < s ∧ prod n a b = diagonal n s

instance (n : Nat) (a b : Mat) (s : Int) : Decidable (certificate n a b s) := by
  unfold certificate
  infer_instance

def inverse8 : Mat :=
  [[1464,528,-264],[-1,2,-1],[-1008,288,720]]

def inverse16 : Mat :=
  [[302616,2290680,603288,430920,-517104],
   [-2328,-840,3696,2640,-3168],[-1,-5,7,5,-6],
   [-211680,-1576800,185760,280800,1321920],
   [2520,1800,-6840,-1800,4320]]

def inverse24 : Mat :=
  [[13038916800,21040008000,1318749600,14822894400,3488436000,-3004756800,-6810283200],
   [-72224460,-19998900,16146900,138204720,30095100,-31452300,-60771060],
   [-432936,-313560,193620,1100712,198660,-308520,-437976],
   [-133,-155,35,436,105,-85,-203],
   [-7832160000,-13418092800,-910224000,-1384992000,901756800,6683040000,15960672000],
   [87847200,42789600,-28576800,-202003200,-30693600,40672800,89964000],
   [423360,302400,-176400,-1098720,-176400,302400,423360]]

theorem terminal8 : certificate 3 inverse8 (rows 8 1) 1728 := by decide +kernel

theorem terminal16 : certificate 5 inverse16 (rows 16 2) 3110400 := by decide +kernel

theorem terminal24 : certificate 7 inverse24 (rows 24 3) 43893964800 := by decide +kernel

theorem rootful : certificate 3
    [[1728,-24,24],[0,-1,1],[-1728,720,1008]] ((rows 12 1).take 3) 1728 :=
  by decide +kernel

def dropThird (a : Mat) : Mat := a.map fun r => r.take 2 ++ r.drop 3

theorem minor4 :
    certificate 2 [[216,504],[-1,1]] (dropThird (rows 4 1)) 720 :=
  by decide +kernel

theorem minor12 :
    certificate 4 [[1872,-168,-120,144],[6,-7,-5,6],[-1728,720,1008,0],[-6,6,6,-6]]
      (dropThird (rows 12 2)) 1728 :=
  by decide +kernel

/-- Exceptional normalized data scaled by 120 and 65520, with 6*H slots. -/
theorem witnesses :
    (rows 4 1).map (fun r => dot r [-504,-1,720]) = [0,0] ∧
    (rows 12 2).map (fun r => dot r [-258264,-2568,-1,393120,2520]) = [0,0,0,0] :=
  by decide +kernel

#print axioms terminal8
#print axioms terminal16
#print axioms terminal24
#print axioms rootful
#print axioms minor4
#print axioms minor12
#print axioms witnesses
end SharpRanks
