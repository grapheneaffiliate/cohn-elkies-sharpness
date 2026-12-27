import Mathlib.Algebra.BigOperators.Fin

/-! Integer operations for the sign-reduced tensor certificate.
Each entry occupies w binary positions. Validity is proved separately. -/
set_option autoImplicit false
namespace Sharpness.Packing.Li.Pack

def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => total f i + f i

def place (w i : ℕ) : ℕ := 1 <<< (w*i)
def rep (w N : ℕ) : ℕ := (place w N - 1) / (place w 1 - 1)
def gap (w n d j : ℕ) : ℕ :=
  rep w (n^j) * rep (w*n^(j+1)) (n^(d-(j+1)))

def block (w n d j i : ℕ) : ℕ :=
  ((place w 1 - 1) * gap w n d j) <<< (w*(n^j*i))

def line (w n d j i A : ℕ) : ℕ :=
  (A &&& block w n d j i) >>> (w*(n^j*i))

def spread (w n j : ℕ) (f : ℕ → ℤ) : ℤ :=
  total (fun a => f a * place w (n^j*a)) n

def half (w : ℕ) : ℕ := 2^(w-1)

def step (w n d j : ℕ) (M : ℕ → ℕ → ℤ) (P : ℤ) : ℤ :=
  let J := rep w (n^d)
  let Z := gap w n d j
  let O := half w
  let U := (P + (↑(O*J) : ℤ)).toNat
  total (fun i =>
    ((line w n d j i U:ℤ) - ↑(O*Z)) * spread w n j (fun a => M a i)) n

def fold (w n d : ℕ) (M : ℕ → ℕ → ℤ) (A : ℕ) : ℕ → ℤ
  | 0 => A
  | i+1 => step w n d i M (fold w n d M A i)

def sphere (w n d q : ℕ) : ℕ :=
  let J := rep w (n^d)
  let O := half w
  let Q := total (fun j => (gap w n d j : ℤ) * spread w n j (fun i => (i:ℤ)^2)) d
  ((Q.toNat + (O-q)*J) &&& (O*J)) >>> (w-1)

def supportOk (w n d q W A : ℕ) : Bool :=
  let J := rep w (n^d)
  let B := place w 1
  ((A &&& ((W-1)*J)) == A) && (A % B == W/2) &&
    ((A &&& ((B-1)*sphere w n d q)) + W/2 == A)

def margins (n d W D : ℕ) := 2*d*W*n^d*D^(d-1)

def transformOk (w n d W D : ℕ) (M : ℕ → ℕ → ℤ) (A : ℕ) : Bool :=
  let J := rep w (n^d)
  let O := half w
  let P := fold w n d M A d
  let Q := (P + ↑((O-margins n d W D)*J)).toNat
  (Q &&& (O*J)) == O*J

def mirror (m i : ℕ) := min (i%m) (m-i%m)
def cmat (m : ℕ) (Q : List ℤ) (i k : ℕ) : ℤ :=
  Q[mirror m (i*k)]?.getD 0

def join (b lo hi : ℕ) := lo + (hi <<< b)

#print axioms transformOk
end Sharpness.Packing.Li.Pack
