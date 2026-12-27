import ExpZeros

/-! The paired critical mesh with a repeated short gap is impossible for the actual signed radial pair. -/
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


theorem mesh_strict (h : Side f (𝓕 f)) (h' : Side (𝓕 f) f)
    (he : ‖e‖ = 1) (hA : 0 < a) (hB : 0 < b)
    (h₁ : Pattern (ShellZero f) a c) (h₂ : Pattern (ShellZero (𝓕 f)) b p)
    (hs : Rate (ShellZero f) s) (ht : Rate (ShellZero (𝓕 f)) s⁻¹) :
    4 < a*b := by
  obtain ⟨k,l,hk,hl,hf,hg⟩ := gaussian_pair h h' hs ht
  have H : FourierData f e k l := ⟨he,h.cont,h.radial,hk,hl,hf,hg⟩
  have P := H.profiles
  obtain ⟨u,hu,hu'⟩ := double_mesh h P.left P.entireF he h₁
  obtain ⟨v,hv,hv'⟩ := double_mesh h' P.right P.entireJ he h₂
  exact Sharpness.radial_mesh H ⟨0,by rw [h.origin];exact one_ne_zero⟩ hA hB hu hv hu' hv'

theorem exclude (hd : 0 < d) (h : Side f (𝓕 f)) (h' : Side (𝓕 f) f) : ¬ ShortPair f := by
  intro hp
  obtain ⟨s,_,hs,ht⟩ := paired_rates hp
  obtain ⟨a,b,c,p,ha,hb,he,h₁,h₂,_⟩ := hp
  have hh := mesh_strict h h' (Angular.unit (⟨0,hd⟩ : Fin d)) ha hb h₁ h₂ hs ht
  exact (lt_irrefl 4) (hh.trans_eq he)

theorem necessary (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) : d = 8 ∨ d = 24 := by
  rcases analytic_alternative hd hr he with h|⟨_,f,h,h',hp⟩
  · exact h
  exact (exclude (by omega) h h' hp).elim


#print axioms mesh_strict
#print axioms exclude
#print axioms necessary
end Sharpness.Packing.Window
