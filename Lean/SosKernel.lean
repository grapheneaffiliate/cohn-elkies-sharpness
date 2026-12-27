import SosAngles

/-! A positive kernel in the two squared lengths and scalar product. -/
set_option autoImplicit false
set_option maxHeartbeats 90000
namespace Sharpness.Packing.CdLS
open Finset

structure Piece where
  k : ℕ
  c : Row
  rows : Bi
abbrev Terms := List Piece

def kernelsOk (d : ℕ) (l : Terms) := l.all fun t => angleOk d t.k t.c

section
variable {R : Type} [Mul R] [Add R]
def correlate (η : ℤ → R) (x y : R) (m : Bi) :=
  foldAdd (η 0) (fun r => eval η x r * eval η y r) m
def whole (η : ℤ → R) (x y t : R) (l : Terms) :=
  foldAdd (η 0) (fun z => correlate η x y z.rows * angular η z.k z.c x y t) l
end

variable {d w n : ℕ} {v : Fin d → ℝ} {p q s : Code} {a b c : ℝ}

theorem good_pair (hx : Good w n v p a) (hy : Good w n v q b) (m : Bi) :
    Good w n v (correlate cst p q m) (correlate iR a b m) :=
  good_fold (fun r => (hx.eval r).mul (hy.eval r)) m

theorem good_whole (hx : Good w n v p a) (hy : Good w n v q b)
    (ht : Good w n v s c) (l : Terms) :
    Good w n v (whole cst p q s l) (whole iR a b c l) :=
  by
    unfold whole
    apply good_fold
    intro z
    exact (good_pair hx hy z.rows).mul (good_angular z.k z.c hx hy ht)

def Psd (d : ℕ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (v : ι → Vec d) (a : ι → ℝ),
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * f (size (v i)) (size (v j)) (dot (v i) (v j))

theorem Psd.add {f g : ℝ → ℝ → ℝ → ℝ} (hf : Psd d f) (hg : Psd d g) :
    Psd d (fun x y t => f x y t + g x y t) := by
  intro ι s v a
  simp only [mul_add,sum_add_distrib]
  exact add_nonneg (hf s v a) (hg s v a)

theorem weighted_psd {f : ℝ → ℝ → ℝ → ℝ} (hf : Psd d f) (m : Bi) :
    Psd d (fun x y t => correlate iR x y m * f x y t) := by
  induction m with
  | nil => intro ι s v a; simp [correlate,foldAdd,iR]
  | cons r m ih =>
    intro ι s v a
    simp only [correlate,foldAdd,add_mul,mul_add,sum_add_distrib]
    refine add_nonneg ?_ (ih s v a)
    convert hf s v (fun i => a i * eval iR (size (v i)) r) using 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

theorem angle_psd {k : ℕ} {r : Row} (h : angleOk d k r = true) :
    Psd d (angular iR k r) := by
  intro ι s v a
  simp_rw [real_angular]
  exact kernel_positive s v a (angle_spec h).1 (angle_spec h).2

theorem whole_psd {l : Terms} (h : kernelsOk d l = true) :
    Psd d (fun x y t => whole iR x y t l) := by
  induction l with
  | nil => intro ι s v a; simp [whole,foldAdd,iR]
  | cons r m ih =>
    simp only [kernelsOk,List.all_cons,Bool.and_eq_true] at h
    intro ι s v a
    simp only [whole,foldAdd,mul_add,sum_add_distrib]
    exact add_nonneg (weighted_psd (d:=d) (f:=angular iR r.k r.c) (angle_psd h.1) r.rows s v a)
      (ih h.2 s v a)

theorem Psd.diag {f : ℝ → ℝ → ℝ → ℝ} (hf : Psd d f) (x : Vec d) :
    0 ≤ f (size x) (size x) (size x) := by
  simpa [size] using hf ({()} : Finset Unit) (fun _ => x) (fun _ => 1)

#print axioms good_whole
#print axioms whole_psd
#print axioms Psd.diag
end Sharpness.Packing.CdLS
