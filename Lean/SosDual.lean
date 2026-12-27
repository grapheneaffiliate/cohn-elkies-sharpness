import SosRaise
import SosRegion

/-! Univariate checks for the spectrum, the transform and the unbounded tail. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option exponentiation.threshold 4096
namespace Sharpness.Packing.CdLS

abbrev rho : ℤ := 2^47
abbrev u1 := X 2100 48 0
abbrev u2 := X 35000 67 0

section
variable {R : Type} [Mul R] [Add R]
def spVal (η : ℤ → R) (q : Row) (x : R) :=
  runSum η (fun j => η (ent q j) * rpow η x j) 48
def phVal (η : ℤ → R) (d : ℕ) (q : Row) (x : R) :=
  runSum η (fun j => η (ent q j * (2:ℤ)^(47-j)) * eval η x (lag d j)) 48
end

theorem good_sp {w n d : ℕ} {v : Fin d → ℝ} {x : Code} {a : ℝ}
    (h : Good w n v x a) (q : Row) :
    Good w n v (spVal cst q x) (spVal iR q a) :=
  good_runSum (fun j => (good_cst (ent q j)).mul (h.rpow j)) _

theorem good_ph {w n d : ℕ} {v : Fin d → ℝ} {x : Code} {a : ℝ}
    (h : Good w n v x a) (D : ℕ) (q : Row) :
    Good w n v (phVal cst D q x) (phVal iR D q a) :=
  good_runSum (fun j => (good_cst (ent q j * (2:ℤ)^(47-j))).mul (h.eval (lag D j))) _

def specOk (q : Row) (Q₀ Q₁ : Bi) :=
  lowerCheck 2100 48 1 0 (spVal cst q u1 - (sq cst u1 Q₀ + u1 * sq cst u1 Q₁))

def dualOk (d : ℕ) (q p : Row) :=
  let z := phVal cst d q u1 - eval cst u1 p
  lowerCheck 2100 48 1 0 z && lowerCheck 2100 48 1 0 (-z)

def farOk (B : ℤ) (p : Row) (U₀ U₁ : Bi) :=
  lowerCheck 2100 48 1 0 (-(cst S * eval cst u1 p +
    cst (rho*S) * sq cst u1 U₀ + cst rho * (cst S * u1 - cst B) * sq cst u1 U₁))

theorem sp_zero (q : Row) : spVal iR q 0 = iR (ent q 0) := by
  rw [spVal,real_runSum,Finset.sum_eq_single_of_mem 0 (by decide)]
  · rw [real_rpow,pow_zero,mul_one]
  intro j _ hj
  rw [real_rpow,zero_pow hj,mul_zero]

theorem good_u1 (x : ℝ) : Good 2100 48 (fun _ : Fin 1 => x) u1 x := good_var (0 : Fin 1)

variable {q p : Row} {Q₀ Q₁ : Bi} {x : ℝ} {B : ℤ} {d : ℕ}

theorem spec_nonneg (h : specOk q Q₀ Q₁ = true) (hx : 0 ≤ x) : 0 ≤ spVal iR q x := by
  have t := good_u1 x
  have hh := ((good_sp t q).sub ((t.sq Q₀).add (t.mul (t.sq Q₁)))).nonneg (fun _ => hx) h
  exact (add_nonneg (sq_nonneg x Q₀) (mul_nonneg hx (sq_nonneg x Q₁))).trans (sub_nonneg.mp hh)

theorem phys_eq (h : dualOk d q p = true) (hx : 0 ≤ x) :
    phVal iR d q x = eval iR x p := by
  have t := good_u1 x
  have y := (good_ph t d q).sub (t.eval p)
  simp only [dualOk,Bool.and_eq_true] at h
  exact sub_eq_zero.mp (le_antisymm (y.nonpos (fun _ => hx) h.2) (y.nonneg (fun _ => hx) h.1))

theorem far_nonpos (h : farOk B p Q₀ Q₁ = true) (hx : 0 ≤ x) (hu : iR B ≤ iR S * x) :
    eval iR x p ≤ 0 := by
  have t := good_u1 x
  have hc := (good_cst S).mul (t.eval p)
  have hs := (good_cst (rho*S)).mul (t.sq Q₀)
  have ht := ((good_cst rho).mul (((good_cst S).mul t).sub (good_cst B))).mul (t.sq Q₁)
  have he := ((hc.add hs).add ht).nonpos (fun _ => hx) h
  have hr : 0 < (rho:ℝ) := by norm_num [rho]
  have hb := mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hu)) (sq_nonneg x Q₁)
  have ha := mul_nonneg (mul_nonneg hr.le scale_pos.le) (sq_nonneg x Q₀)
  apply nonpos_of_mul_nonpos_right _ scale_pos
  rw [Int.cast_mul] at he
  change (S:ℝ) * eval iR x p ≤ 0
  unfold iR at *
  linarith only [ha,hb,he]

#print axioms spec_nonneg
#print axioms phys_eq
#print axioms far_nonpos
end Sharpness.Packing.CdLS
