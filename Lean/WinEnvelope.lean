import WinTransform
import WinHeatJet

/-! Uniform bounds independent of the chosen direction. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem uniform_finite {X : Type} (f : ℕ → X → ℝ) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x) (n : ℕ)
    (h : ∀ m ≤ n, ∃ C : ℝ, 0 < C ∧ ∀ x, f m x ≤ C * g x) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ≤ n, ∀ x, f m x ≤ C * g x := by
  induction n with
  | zero =>
    obtain ⟨C,hC,hf⟩ := h 0 le_rfl
    exact ⟨C,hC,fun m hm => (Nat.eq_zero_of_le_zero hm).symm ▸ hf⟩
  | succ n ih =>
    obtain ⟨C,hC,hf⟩ := ih (fun m hm => h m (by omega))
    obtain ⟨B,hB,hb⟩ := h _ le_rfl
    refine ⟨max C B,hC.trans_le (le_max_left _ _),fun m hm x => ?_⟩
    rcases Nat.eq_or_lt_of_le hm with rfl|hl
    · exact (hb x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg _))
    exact (hf m (by omega) x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg _))

theorem Smooth.bound (h : Smooth φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : Space d, ‖e‖ ≤ 1 → ∀ n ≤ 3, ∀ x, |D e φ n x| ≤ C := by
  let X := {e : Space d // ‖e‖ ≤ 1} × Space d
  have hx (n : ℕ) (hn : n ≤ 3) :
      ∃ C : ℝ, 0 < C ∧ ∀ z : X, |D z.1.val φ n z.2| ≤ C * 1 := by
    let G := fun x => (2*π)^n * (‖x‖^n * ‖φ x‖)
    have hi : Integrable G := (h.pow hn).const_mul _
    have hp : 0 ≤ ∫ x, G x := integral_nonneg fun x => by unfold G;positivity
    refine ⟨(∫ x, G x)+1,by positivity,fun z => ?_⟩
    rw [mul_one]
    exact (Complex.abs_re_le_norm _).trans
      ((Real.norm_fourier_le_integral_norm (mono z.1.val φ n) z.2).trans
        ((integral_mono (h.mono_int z.1.property hn).norm hi
          (mono_bound z.1.property φ n)).trans (le_add_of_nonneg_right one_pos.le)))
  obtain ⟨C,hC,hh⟩ := uniform_finite (fun n (z : X) => |D z.1.val φ n z.2|)
    (fun _ => 1) (fun _ => zero_le_one) 3 hx
  exact ⟨C,hC,fun e he n hn x => (hh n hn (⟨e,he⟩,x)).trans_eq (mul_one C)⟩

theorem heat_envelope (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ 3, ∀ x : Space d, ‖x‖^n * heat π x ≤ C * heat (π/2) x := by
  refine uniform_finite _ _ (fun x => (heat_pos _ _).le) _ ?_
  intro n _
  obtain ⟨C,hc,h⟩ := heat_absorb Real.pi_pos n
  exact ⟨C,hc,fun x => h ‖x‖ (norm_nonneg _)⟩


#print axioms Smooth.bound
#print axioms heat_envelope
end Sharpness.Packing.Window
