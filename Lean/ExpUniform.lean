import ExpSwap

/-! Uniform truncated exponential bounds for each of the two joint marginals. -/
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


def Capped (f : Space d → ℂ) (α : ℝ) :=
  ∃ M : ℝ, ∀ n, (∫ z, cap α n z.1 * mass f z.1 z.2 ∂pairVol d) ≤ M

theorem low_cap (hα : 0 < α) (n : ℕ) (f : Space d → ℂ) (z : Space d × Space d) :
    cap α n z.1 * mass f z.1 z.2 ≤
      Real.exp α * mass f z.1 z.2 + diagonal f α n z := by
  have hm := mass_nn f z.1 z.2
  have hc := cap_pos α n z.1
  unfold diagonal
  rcases le_total (U z.1) 1 with hu|hu
  · have hi := (cap_le α n z.1).trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hα.le hu))
    exact (mul_le_mul_of_nonneg_right hi hm).trans (le_add_of_nonneg_right
      (mul_nonneg hc.le (mul_nonneg (pow_nonneg (U_nn _) _) hm)))
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hm (one_le_pow₀ hu)) hc.le).trans
    (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hm))

theorem capped_of_diagonal (h : Side f g) (h' : Side g f) (hα : 0 < α)
    (hB : ∀ n, (∫ z, diagonal f α n z ∂pairVol d) ≤ B) : Capped f α := by
  have hi := mass_int h h'
  have he := hi.const_mul (Real.exp α)
  refine ⟨Real.exp α * (∫ z, mass f z.1 z.2 ∂pairVol d) + B,fun n => ?_⟩
  have hv := diagonal_int h h' α n
  have ht := integral_mono (cap_prod hi α n) (he.add hv) (low_cap hα n f)
  simp only [Pi.add_apply] at ht
  rw [integral_add he hv,integral_const_mul] at ht
  exact ht.trans (add_le_add le_rfl (hB n))

variable {R' b' C' : ℝ}

theorem combined (h : Side f g) (h' : Side g f)
    (h₁ : Estimate f s c R b C) (h₂ : Estimate g t p R' b' C')
    (ht : s*t = 1) (hα : 0 < α) (hβ : 0 < β) (he : α = β*s) (ha : α < b) (hb : β < b') :
    Capped f α := by
  obtain ⟨M,hM⟩ := h₁.uniform h h' hα ha
  obtain ⟨N,hN⟩ := h₂.uniform h' h hβ hb
  refine capped_of_diagonal (B:=(M+s*N)/c) h h' hα ?_
  intro n
  rw [le_div_iff₀ h₁.diag,mul_comm]
  exact (swap_integral h h' h₁.rate h₂.diag ht hβ he n).trans
    (add_le_add (hM n) (mul_le_mul_of_nonneg_left (hN n) h₁.rate.le))

theorem capped_pair (h : Side f g) (h' : Side g f)
    (hs : Rate (ShellZero f) s) (ht : Rate (ShellZero g) s⁻¹) :
    ∃ α β, 0 < α ∧ 0 < β ∧ Capped f α ∧ Capped g β := by
  obtain ⟨c,R,b,C,h₁⟩ := estimate h h' hs
  obtain ⟨p,R',b',C',h₂⟩ := estimate h' h ht
  have hp := h₁.rate
  obtain ⟨β,hβ,hb⟩ := exists_between (lt_min (div_pos h₁.decay hp) h₂.decay)
  have ha := (lt_div_iff₀ hp).mp (lt_min_iff.mp hb).1
  have hj := (lt_min_iff.mp hb).2
  have hα := mul_pos hβ hp
  exact ⟨β*s,β,hα,hβ,combined h h' h₁ h₂ (mul_inv_cancel₀ hp.ne') hα hβ rfl ha hj,
    combined h' h h₂ h₁ (inv_mul_cancel₀ hp.ne') hβ hα
      (by rw [mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]) hj ha⟩


#print axioms capped_of_diagonal
#print axioms combined
#print axioms capped_pair
end Sharpness.Packing.Window
