import SosResidual
import Mathlib.Tactic.FinCases

/-! The sign on the region of triples of distinct points. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096
namespace Sharpness.Packing.CdLS

theorem scale_pos : 0 < iR S := by norm_num [iR,S]
theorem zsq_pos : 0 < iR ZSq := by norm_num [iR,ZSq]

variable {A B : ℤ} {x y t : ℝ}

theorem reg_nonneg {r : Fin 7 → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hx : iR A ≤ iR S * x) (hy : iR A ≤ iR S * y)
    (ux : iR S * x ≤ iR B) (uy : iR S * y ≤ iR B)
    (hg : t*t ≤ x*y) (ht : iR A ≤ iR S * (x+y-t-t)) :
    0 ≤ reg iR A B x y t r := by
  have l := sub_nonneg.mpr hx
  have m := sub_nonneg.mpr hy
  have u := sub_nonneg.mpr ux
  have v := sub_nonneg.mpr uy
  have g := sub_nonneg.mpr hg
  have w := sub_nonneg.mpr ht
  have a := scale_pos.le
  unfold reg
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg a a) (hr _))
    (mul_nonneg (mul_nonneg l m) (hr _)))
    (mul_nonneg (mul_nonneg a (add_nonneg l m)) (hr _)))
    (mul_nonneg (mul_nonneg (mul_nonneg a a) g) (hr _)))
    (mul_nonneg (mul_nonneg a w) (hr _)))
    (mul_nonneg (mul_nonneg u v) (hr _)))
    (mul_nonneg (mul_nonneg a (add_nonneg u v)) (hr _))

theorem region_spec {Y : Terms} {z : Fin 7 → Code}
    (hp : ∀ j, Positive (z j)) (hc : regionOk A B z Y = true)
    (hA : 0 ≤ iR A) (hB : iR B ≤ iR S * 16)
    (hx : iR A ≤ iR S * x) (hy : iR A ≤ iR S * y)
    (ux : iR S * x ≤ iR B) (uy : iR S * y ≤ iR B)
    (hg : t*t ≤ x*y) (ht : iR A ≤ iR S * (x+y-t-t)) :
    whole iR x y t Y < 0 := by
  let v : Fin 3 → ℝ := ![x,y,t]
  choose r hr hz using (fun j => hp j v)
  have h := good_residual A B Y hz
  simp only [regionOk,Bool.and_eq_true] at hc
  obtain ⟨hl,hu⟩ := hc
  have hv : ∀ j, |v j| ≤ 16 := by
    have hn := nonneg_of_mul_nonneg_right (hA.trans hx) scale_pos
    have hm := nonneg_of_mul_nonneg_right (hA.trans hy) scale_pos
    have hu₁ := le_of_mul_le_mul_left (ux.trans hB) scale_pos
    have hu₂ := le_of_mul_le_mul_left (uy.trans hB) scale_pos
    have hb : x*y ≤ 16*16 := mul_le_mul hu₁ hu₂ hm (by norm_num)
    intro j
    fin_cases j
    · exact (abs_of_nonneg hn).le.trans hu₁
    · exact (abs_of_nonneg hm).le.trans hu₂
    · change |t| ≤ 16
      rw [abs_le]
      constructor <;> nlinarith
  have he := (le_abs_self _).trans (h.compact (L:=16) (by norm_num) hv hl hu)
  have hb : (grid:ℝ)^3 * (err * (16:ℝ)^(grid-1)) < iR reserved := by
    norm_num [grid,err,iR,reserved]
  have hq : iR ZSq * whole iR x y t Y + reg iR A B x y t r + iR reserved < iR reserved :=
    he.trans_lt hb
  have hh := reg_nonneg hr hx hy ux uy hg ht
  apply neg_of_mul_neg_right _ zsq_pos.le
  linarith only [hq,hh]

#print axioms reg_nonneg
#print axioms region_spec
end Sharpness.Packing.CdLS
