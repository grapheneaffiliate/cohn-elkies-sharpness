import SosKernel

/-! Check the multivariate identity allowing a rigorously bounded remainder. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096
namespace Sharpness.Packing.CdLS

abbrev S : ℤ := 2^640
abbrev ZSq : ℤ := 2^512
abbrev reserved : ℤ := 2^1688
abbrev err : ℕ := 2^1588

def reg {R : Type} [Mul R] [Add R] [Sub R] (η : ℤ → R) (A B : ℤ) (x y t : R) (z : Fin 7 → R) :=
  let l := η S
  let a := η A
  let b := η B
  l*l*z 0 + (l*x-a)*(l*y-a)*z 1 + l*((l*x-a)+(l*y-a))*z 2 +
  l*l*(x*y-t*t)*z 3 + l*(l*(x+y-t-t)-a)*z 4 + (b-l*x)*(b-l*y)*z 5 +
  l*((b-l*x)+(b-l*y))*z 6

def residual {R : Type} [Mul R] [Add R] [Sub R] (η : ℤ → R) (A B : ℤ)
    (x y t : R) (z : Fin 7 → R) (Y : Terms) :=
  η ZSq * whole η x y t Y + reg η A B x y t z + η reserved

def regionOk (A B : ℤ) (z : Fin 7 → Code) (Y : Terms) : Bool :=
  let p := residual cst A B xx yy zz z Y
  lowerCheck width grid 3 err p && lowerCheck width grid 3 err (-p)

theorem good_reg (A B : ℤ) {v : Fin 3 → ℝ} {z : Fin 7 → Code} {r : Fin 7 → ℝ}
    (hz : ∀ j, Good width grid v (z j) (r j)) :
    Good width grid v (reg cst A B xx yy zz z) (reg iR A B (v 0) (v 1) (v 2) r) := by
  have hx : Good width grid v xx (v 0) := good_var (0 : Fin 3)
  have hy : Good width grid v yy (v 1) := good_var (1 : Fin 3)
  have ht : Good width grid v zz (v 2) := good_var (2 : Fin 3)
  have hs : Good width grid v (cst S) (iR S) := good_cst _
  have ha : Good width grid v (cst A) (iR A) := good_cst _
  have hb : Good width grid v (cst B) (iR B) := good_cst _
  unfold reg
  have l := (hs.mul hx).sub ha
  have m := (hs.mul hy).sub ha
  have u := hb.sub (hs.mul hx)
  have w := hb.sub (hs.mul hy)
  have e₀ := (hs.mul hs).mul (hz 0)
  have e₁ := (l.mul m).mul (hz 1)
  have e₂ := (hs.mul (l.add m)).mul (hz 2)
  have e₃ := ((hs.mul hs).mul ((hx.mul hy).sub (ht.mul ht))).mul (hz 3)
  have e₄ := (hs.mul ((hs.mul (((hx.add hy).sub ht).sub ht)).sub ha)).mul (hz 4)
  have e₅ := (u.mul w).mul (hz 5)
  have e₆ := (hs.mul (u.add w)).mul (hz 6)
  exact (((((e₀.add e₁).add e₂).add e₃).add e₄).add e₅).add e₆

theorem good_residual (A B : ℤ) (Y : Terms) {v : Fin 3 → ℝ}
    {z : Fin 7 → Code} {r : Fin 7 → ℝ} (hz : ∀ j, Good width grid v (z j) (r j)) :
    Good width grid v (residual cst A B xx yy zz z Y)
      (residual iR A B (v 0) (v 1) (v 2) r Y) := by
  have hx : Good width grid v xx (v 0) := good_var (0 : Fin 3)
  have hy : Good width grid v yy (v 1) := good_var (1 : Fin 3)
  have ht : Good width grid v zz (v 2) := good_var (2 : Fin 3)
  exact (((good_cst ZSq).mul (good_whole hx hy ht Y)).add (good_reg A B hz)).add (good_cst _)

#print axioms good_residual
end Sharpness.Packing.CdLS
