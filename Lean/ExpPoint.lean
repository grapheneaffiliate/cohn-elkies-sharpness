import ExpLower

/-! A uniform capped square moment and directional control give pointwise Gaussian decay. -/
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


theorem ball_algebra {M : ℝ} (hM : 0 < M) (d : ℕ) (α X t : ℝ)
    (h : (t/(2*M))^d * vol d 1 * (Real.exp (α/2*X) / Real.exp α * (t/2)^2) ≤ B) :
    t^(d+2)*Real.exp (α/2*X) ≤ B / (vol d 1 / ((2*M)^d * Real.exp α * 4)) := by
  have hV := Angular.vpos d
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h
  rw [div_pow,pow_add]
  field_simp
  norm_num

theorem root_algebra (d : ℕ) (t X α : ℝ) (h : t^(d+2)*Real.exp (α/2*X) ≤ B) :
    t ≤ max 1 B * Real.exp (-(α/2 / ((d+2:ℕ):ℝ)) * X) := by
  let k := α/2 / ((d+2:ℕ):ℝ)
  have he : ((d+2:ℕ):ℝ)*(k*X) = α/2*X := by
    have hp : 0 < ((d+2:ℕ):ℝ) := by positivity
    unfold k
    field_simp
  have ht : (t*Real.exp (k*X))^(d+2) ≤ B := by
    rw [mul_pow,← Real.exp_natCast_mul,he];exact h
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  rcases le_total (t*Real.exp (k*X)) 1 with h₁|h₁
  · exact h₁.trans (le_max_left _ _)
  exact (le_self_pow₀ h₁ (show d+2 ≠ 0 by omega)).trans (ht.trans (le_max_right _ _))

theorem pointwise (h : Side f g) (h' : Side g f) (hα : 0 < α) (ha : Spatial f α) :
    ∃ a : ℝ, 0 < a ∧ GaussianDecay f a := by
  obtain ⟨M,hM,hm⟩ := amplitude h h'
  obtain ⟨B,hB⟩ := ha
  let C := B / (vol d 1 / ((2*M)^d * Real.exp α * 4))
  refine ⟨α/2 / ((d+2:ℕ):ℝ),by positivity,max 1 C,le_max_left _ _,fun x => ?_⟩
  rcases (norm_nonneg (f x)).eq_or_lt with hz|hz
  · rw [← hz]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le
  obtain ⟨h₁,h₂⟩ := hm x
  have hl := ball_lower h h' hα hB (div_pos hz (by positivity : 0 < 2*M)) h₁ h₂
  exact root_algebra d ‖f x‖ (U x) α (ball_algebra hM d α _ _ hl)

theorem gaussian_pair (h : Side f g) (h' : Side g f)
    (hs : Rate (ShellZero f) s) (ht : Rate (ShellZero g) s⁻¹) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ GaussianDecay f a ∧ GaussianDecay g b := by
  obtain ⟨α,β,hα,hβ,ha,hb⟩ := capped_pair h h' hs ht
  obtain ⟨a,ha,hl⟩ := pointwise h h' (half_pos hα) (transfer h h' hα ha)
  obtain ⟨b,hb,hr⟩ := pointwise h' h (half_pos hβ) (transfer h' h hβ hb)
  exact ⟨a,b,ha,hb,hl,hr⟩


#print axioms ball_algebra
#print axioms root_algebra
#print axioms pointwise
#print axioms gaussian_pair
end Sharpness.Packing.Window
