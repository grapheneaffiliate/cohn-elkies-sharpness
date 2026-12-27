import BlkTrace

/-! Propagate the single-point bound through a block of length at most H. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}


theorem trace_sum (hg : Continuous g) (hh : Continuous h)
    (p : ∀ t, HasDerivAt F (2*g t*h t) t) (hF : ∀ t, g t ^ 2 ≤ F t)
    (hH : 0 < H) (hb : b ≤ a + H) (hy : y ∈ Set.Icc a b) :
    energy g a b ≤ 2*H*F y + (2*H)^2 * energy h a b := by
  let C := 2*H*F y + energy g a b + (2*H)^2 * energy h a b
  have hab := hy.1.trans hy.2
  have hC : 0 ≤ C := by
    have hf := (sq_nonneg _).trans (hF y)
    have h₁ := energy_nonneg g hab
    have h₂ := energy_nonneg h hab
    unfold C
    positivity
  have he : 2*H*energy g a b ≤ H*C := by
    unfold energy
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ ≤ ∫ _ in a..b, C := by
        apply intervalIntegral.integral_mono_on hab
          ((continuous_const.mul (hg.pow 2)).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
        intro x hx
        unfold C
        exact (mul_le_mul_of_nonneg_left (hF x) (by positivity : 0 ≤ 2*H)).trans (by
          linarith only [trace_control hg hh p (K:=2*H) (by positivity) hx hy])
      _ ≤ _ := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) hC
  have hc := le_of_mul_le_mul_left
    (show H*(2*energy g a b) ≤ H*C by linarith only [he]) hH
  unfold C at hc
  linarith only [hc]

theorem Jet.low (p : Jet w f g h) (ha : Pin w f a)
    (hH : 0 < H) (hab : a ≤ b) (hb : b ≤ a+H) :
    energy w a b ≤ (2*H)^2 * energy f a b := by
  have hd (t : ℝ) : HasDerivAt (fun x => w x ^ 2) (2*w t*f t) t := by
    have e := (p.first t).pow 2
    norm_num at e
    exact e
  simpa [ha.1] using trace_sum p.cw p.cf hd (fun _ => le_rfl) hH hb
    (show a ∈ Set.Icc a b from ⟨le_rfl,hab⟩)

theorem Jet.spread (p : Jet w f g h) (hk : 0 ≤ k) (hH : 0 < H)
    (hb : b ≤ a+H) (hy : y ∈ Set.Icc a b) :
    energy g a b ≤ 2*H*state f g k y + (2*H)^2 * energy (rest f h k) a b := by
  refine trace_sum p.cg (p.cr k) ?_ (fun t => le_add_of_nonneg_right
    (mul_nonneg hk (sq_nonneg _))) hH hb hy
  intro t
  convert ((p.third t).pow 2).add (((p.second t).pow 2).const_mul k) using 1
  · rfl
  unfold rest
  ring


#print axioms trace_sum
#print axioms Jet.low
#print axioms Jet.spread
end Sharpness.Packing.Clamp
