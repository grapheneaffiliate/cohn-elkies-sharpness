import SosExp

/-! The bound on the two coincident terms and the diagonal term. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
namespace Sharpness.Packing.CdLS
def den2 : ℤ := (Nat.factorial 48:ℤ) * S^47

def link {R : Type} [Mul R] [Add R] [Sub R] (η : ℤ → R) (x : R) (A B E : ℤ)
    (p : Row) (Y : Terms) (L M : Bi) : R :=
  let a := η A
  let b := η B
  let z := η 0
  let u := η S * x
  let c := η rho
  η den * (eval η x p + η 2 * c * whole η x z z Y + c * sq η x L) +
    c * (η E * (tay η (a-u) 48).1) * whole η x x x Y +
    c * η den2 * (u-a) * (b-u) * sq η x M

def linkOk (A B E : ℤ) (p : Row) (Y : Terms) (L M : Bi) : Bool :=
  lowerCheck 35000 67 1 0 (-(link cst u2 A B E p Y L M))

variable {A B E : ℤ} {p : Row} {Y : Terms} {L M : Bi}

theorem good_link (A B E : ℤ) (x : ℝ) (p : Row) (Y : Terms) (L M : Bi) :
    Good 35000 67 (fun _ : Fin 1 => x) (link cst u2 A B E p Y L M)
      (link iR x A B E p Y L M) := by
  have h : Good 35000 67 (fun _ : Fin 1 => x) u2 x := good_var (0 : Fin 1)
  have s := (good_cst S).mul h
  have r := good_whole h (good_cst 0) (good_cst 0) Y
  have z := good_whole h h h Y
  have a := ((good_cst 2).mul (good_cst rho)).mul r
  have u := ((h.eval p).add a).add ((good_cst rho).mul (h.sq L))
  have g := (good_tay ((good_cst A).sub s) 48).1
  have t := ((good_cst rho).mul ((good_cst E).mul g)).mul z
  have w := ((good_cst rho).mul (good_cst den2)).mul (s.sub (good_cst A))
  exact (((good_cst den).mul u).add t).add ((w.mul ((good_cst B).sub s)).mul (h.sq M))

theorem rho_pos : 0 < iR rho := by norm_num [iR,rho]
theorem den2_pos : 0 < iR den2 := by
  have hs := scale_pos
  unfold den2 iR at *
  push_cast
  positivity

theorem link_bound (he : expOk A E = true) (ha : 0 ≤ iR A)
    (h : linkOk A B E p Y L M = true) {x : ℝ} (hx : 0 ≤ x)
    (hl : iR A ≤ iR S * x) (hu : iR S * x ≤ iR B)
    (hd : 0 ≤ whole iR x x x Y) :
    eval iR x p + 2 * iR rho * whole iR x 0 0 Y +
      Real.exp (-x) * iR rho * whole iR x x x Y ≤ 0 := by
  have ht := (good_link A B E x p Y L M).nonpos (fun _ => hx) h
  have hL := mul_nonneg (mul_nonneg den_pos.le rho_pos.le) (sq_nonneg x L)
  have hM := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg rho_pos.le den2_pos.le)
    (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu)) (sq_nonneg x M)
  have hT := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (near_exp he ha hl) rho_pos.le) hd
  have hz : iR 0 = 0 := Int.cast_zero
  have h₂ : iR 2 = 2 := Int.cast_ofNat _
  unfold link at ht
  rw [hz,h₂] at ht
  apply nonpos_of_mul_nonpos_right _ den_pos
  linarith only [hT,ht,hL,hM]

#print axioms good_link
#print axioms link_bound
end Sharpness.Packing.CdLS
