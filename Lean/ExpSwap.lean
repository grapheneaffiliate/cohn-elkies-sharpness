import ExpBound

/-! The signed cross terms become nonnegative after a common monotone cutoff in reciprocal coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {α β p q : ℝ}
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem gate_cross (hβ : 0 < β) (he : α = β*s) (u v : ℝ) (n : ℕ) :
    0 ≤ (s*u-v)*(gate n (α*u) - gate n (β*v)) := by
  rw [he,mul_assoc]
  rcases le_total v (s*u) with h|h
  · exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (gate_mono n (mul_le_mul_of_nonneg_left h hβ.le)))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
    (sub_nonpos.mpr (gate_mono n (mul_le_mul_of_nonneg_left h hβ.le)))

def diagonal (f : Space d → ℂ) (α : ℝ) (n : ℕ) (z : Space d × Space d) :=
  cap α n z.1 * ((U z.1)^5 * mass f z.1 z.2)

theorem diagonal_int (h : Side f g) (h' : Side g f) (α : ℝ) (n : ℕ) :
    Integrable (diagonal f α n) (pairVol d) := cap_prod (fifth_int h h') α n

theorem swap_point (h' : Side g f) (hs : 0 < s) (hp : 0 < p)
    (ht : s*t = 1) (hβ : 0 < β) (he : α = β*s) (n : ℕ) (z : Space d × Space d) :
    c * diagonal f α n z ≤
      weightedRow f s c α n z + s * weightedRow g t p β n z.swap := by
  obtain ⟨y,ξ⟩ := z
  have hx : 0 ≤ (s*U y - U ξ) * (cap α n y - cap β n ξ) :=
    gate_cross hβ he _ _ _
  have hm := mass_nn f y ξ
  have hu := mul_nonneg (mul_nonneg hx (Z_nn y ξ)) hm
  have hv := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs.le
    (cap_pos β n ξ).le) hp.le) (pow_nonneg (U_nn ξ) 5)) hm
  have hh : s*(t*U ξ-U y) = U ξ-s*U y := by rw [mul_sub,← mul_assoc,ht,one_mul]
  have ha := congrArg (fun a => a * cap β n ξ * Z y ξ * mass f y ξ) hh
  simp only [diagonal,weightedRow,row,Prod.swap]
  rw [← Z_comm y ξ,← mass_comm h' y ξ]
  linarith only [ha,hu,hv]

theorem swap_integral (h : Side f g) (h' : Side g f) (hs : 0 < s) (hp : 0 < p)
    (ht : s*t = 1) (hβ : 0 < β) (he : α = β*s) (n : ℕ) :
    c * (∫ z, diagonal f α n z ∂pairVol d) ≤
      (∫ z, weightedRow f s c α n z ∂pairVol d) +
        s * (∫ z, weightedRow g t p β n z ∂pairVol d) := by
  have hi := weighted_int h h' s c α n
  have hj := (weighted_int h' h t p β n).swap.const_mul s
  have hk := (diagonal_int h h' α n).const_mul c
  have hl := integral_mono hk (hi.add hj) (swap_point h' hs hp ht hβ he n)
  have ha := integral_add hi hj
  simp only [Pi.add_apply] at hl
  rw [ha,integral_const_mul,integral_const_mul] at hl
  rw [← integral_prod_swap (μ:=volume) (ν:=volume) (weightedRow g t p β n)]
  exact hl


#print axioms gate_cross
#print axioms swap_point
#print axioms swap_integral
end Sharpness.Packing.Window
