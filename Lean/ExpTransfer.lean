import ExpUniform

/-! Transfer capped exponential moments of the window to the original spatial density. -/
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


def Spatial (f : Space d → ℂ) (α : ℝ) :=
  ∃ M : ℝ, ∀ n, (∫ x, cap α n x * density2 f x) ≤ M

theorem total_heat_pos (d : ℕ) (ha : 0 < a) : 0 < ∫ x : Space d, heat a x :=
  integral_pos_of_integrable_nonneg_ne_zero (x:=(0:Space d)) (heat_cont _)
    (heat_int d ha) (fun x => (heat_pos _ x).le) (heat_pos _ _).ne'

theorem heat_shift_bound (hα : 0 < α) (n : ℕ) (a : ℝ) (x y : Space d) :
    cap (α/2) n x * heat (a+α) (x-y) ≤ cap α n y * heat a (x-y) := by
  refine (mul_le_mul_of_nonneg_right (cap_shift hα n x y) (heat_pos _ _).le).trans ?_
  rw [mul_assoc,heat,heat,U,← Real.exp_add,show α*‖x-y‖^2 + -(a+α)*‖x-y‖^2 =
    -a*‖x-y‖^2 by ring]

theorem transfer_one (h : Side f g) (h' : Side g f) (hα : 0 < α) (n : ℕ) :
    (∫ x, cap (α/2) n x * density2 f x) * (∫ y : Space d, heat (π+π+α) y) ≤
      ∫ z, cap α n z.1 * mass f z.1 z.2 ∂pairVol d := by
  let F := fun x => cap (α/2) n x * density2 f x
  have hi := density2_int h h'
  have hF : Integrable F := cap_int hi _ _
  have hc : Continuous F := (cap_cont _ _ _).mul (density2_cont h.cont)
  have hv := shifted hc (heat_cont _) hF (heat_int d (by positivity : 0 < π+π+α))
  have hw : Integrable (fun z : Space d × Space d => density2 f z.2 * heat (π+π) (z.2-z.1))
      (pairVol d) := (shifted (density2_cont h.cont) (heat_cont (π+π)) hi
    (heat_int d (by positivity : 0 < π+π))).swap
  have hh := cap_prod hw α n
  have hl : (∫ z, F z.1 * heat (π+π+α) (z.1-z.2) ∂pairVol d) =
      (∫ x, F x)*(∫ y : Space d, heat (π+π+α) y) := by
    rw [integral_prod _ hv]
    simp only [integral_const_mul,integral_sub_left_eq_self,integral_mul_const]
  have he : (∫ z, cap α n z.1 * mass f z.1 z.2 ∂pairVol d) =
      ∫ z, cap α n z.1 * (density2 f z.2 * heat (π+π) (z.2-z.1)) ∂pairVol d := by
    rw [integral_prod _ (cap_prod (mass_int h h') α n),integral_prod _ hh]
    simp only [integral_const_mul,mass,density2,V_square h h']
  rw [he,← show (∫ z, F z.1 * heat (π+π+α) (z.1-z.2) ∂pairVol d) =
    (∫ x, cap (α/2) n x * density2 f x)*(∫ y : Space d, heat (π+π+α) y) from hl,
    ← integral_prod_swap (μ:=volume) (ν:=volume)
      (fun z : Space d × Space d => F z.1 * heat (π+π+α) (z.1-z.2))]
  refine integral_mono hv.swap hh (fun z => ?_)
  simp only [Prod.fst_swap,Prod.snd_swap,F]
  linarith only [mul_le_mul_of_nonneg_right (heat_shift_bound hα n (π+π) z.2 z.1)
    (show 0 ≤ density2 f z.2 from sq_nonneg _)]

theorem transfer (h : Side f g) (h' : Side g f) (hα : 0 < α) (ha : Capped f α) :
    Spatial f (α/2) := by
  obtain ⟨M,hm⟩ := ha
  refine ⟨M/(∫ y : Space d, heat (π+π+α) y),fun n => ?_⟩
  rw [le_div_iff₀ (total_heat_pos d (by positivity))]
  exact (transfer_one h h' hα n).trans (hm n)


#print axioms heat_shift_bound
#print axioms transfer_one
#print axioms transfer
end Sharpness.Packing.Window
