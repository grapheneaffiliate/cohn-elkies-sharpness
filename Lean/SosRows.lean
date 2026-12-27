import SosBounds

/-! Evaluating the same polynomial on integer codes and on real numbers. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Sharpness.Packing.CdLS

abbrev Row := List ℤ
abbrev Bi := List Row
abbrev Tri := List Bi
abbrev Block := List Tri

section
variable {R : Type} [Add R] [Mul R]

def horner {α : Type} (zero : R) (f : α → R) (x : R) : List α → R
  | [] => zero
  | [c] => f c
  | c :: t :: ts => f c + x * horner zero f x (t :: ts)

def foldAdd {α : Type} (zero : R) (f : α → R) : List α → R
  | [] => zero
  | c :: t => f c + foldAdd zero f t

def eval (η : ℤ → R) (x : R) (r : Row) := horner (η 0) η x r
def eval3 (η : ℤ → R) (x y z : R) (r : Tri) :=
  horner (η 0) (horner (η 0) (eval η x) y) z r

def squares {α : Type} (η : ℤ → R) (f : α → R) (rows : List α) :=
  foldAdd (η 0) (fun r => f r * f r) rows
def sq (η : ℤ → R) (x : R) := squares η (eval η x)
def sq3 (η : ℤ → R) (x y z : R) := squares η (eval3 η x y z)
end

noncomputable def iR (x : ℤ) : ℝ := x

variable {d w n : ℕ} {v : Fin d → ℝ} {p q s : Code} {a b c : ℝ}
    {α : Type} {f : α → Code} {g : α → ℝ}

theorem good_horner (h : Good w n v p a) (hf : ∀ j, Good w n v (f j) (g j)) (r : List α) :
    Good w n v (horner (cst 0) f p r) (horner (iR 0) g a r) := by
  induction r with
  | nil => exact good_cst 0
  | cons x xs ih =>
    cases xs with
    | nil => exact hf x
    | cons y ys => exact (hf x).add (h.mul ih)

theorem good_fold (hf : ∀ j, Good w n v (f j) (g j)) (r : List α) :
    Good w n v (foldAdd (cst 0) f r) (foldAdd (iR 0) g r) := by
  induction r with
  | nil => exact good_cst 0
  | cons x xs ih => exact (hf x).add ih

theorem Good.eval (h : Good w n v p a) (r : Row) :
    Good w n v (eval cst p r) (eval iR a r) := good_horner h good_cst r

theorem good_squares (hf : ∀ j, Good w n v (f j) (g j)) (rs : List α) :
    Good w n v (squares cst f rs) (squares iR g rs) :=
  good_fold (fun j => (hf j).mul (hf j)) rs

theorem Good.sq (h : Good w n v p a) (r : Bi) :
    Good w n v (sq cst p r) (sq iR a r) := good_squares h.eval r

theorem Good.sq3 (hx : Good w n v p a) (hy : Good w n v q b) (hz : Good w n v s c)
    (r : Block) : Good w n v (sq3 cst p q s r) (sq3 iR a b c r) :=
  good_squares (good_horner hz (good_horner hy hx.eval)) r

theorem squares_nonneg (g : α → ℝ) (r : List α) : 0 ≤ squares iR g r := by
  induction r with
  | nil => exact (Int.cast_zero (R:=ℝ)).symm.le
  | cons x xs ih => exact add_nonneg (mul_self_nonneg _) ih

theorem sq_nonneg (a : ℝ) (r : Bi) : 0 ≤ sq iR a r := squares_nonneg _ _
theorem sq3_nonneg (a b c : ℝ) (r : Block) : 0 ≤ sq3 iR a b c r := squares_nonneg _ _

#print axioms Good.sq3
#print axioms sq3_nonneg
end Sharpness.Packing.CdLS
