import WinReal

/-! The product rule through order three, retaining the analytic derivative data. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


section Products

variable {w₀ w₁ w₂ w₃ v₀ v₁ v₂ v₃ : ℝ → ℝ}

theorem product_jet (p : Jet w₀ w₁ w₂ w₃) (q : Jet v₀ v₁ v₂ v₃) :
    Jet (fun t => w₀ t * v₀ t)
      (fun t => w₁ t * v₀ t + w₀ t * v₁ t)
      (fun t => w₂ t*v₀ t + 2*(w₁ t*v₁ t) + w₀ t*v₂ t)
      (fun t => w₃ t*v₀ t + 3*(w₂ t*v₁ t) + 3*(w₁ t*v₂ t) + w₀ t*v₃ t) := by
  refine ⟨fun t => (p.first t).mul (q.first t),?_,?_,?_⟩
  · intro t
    convert ((p.second t).mul (q.first t)).add ((p.first t).mul (q.second t)) using 1
    ring
  · intro t
    convert (((p.third t).mul (q.first t)).add (((p.second t).mul
      (q.second t)).const_mul (2:ℝ))).add ((p.first t).mul (q.third t)) using 1
    ring
  exact (((p.last.mul q.cw).add (continuous_const.mul (p.cg.mul q.cf))).add
    (continuous_const.mul (p.cf.mul q.cg))).add (p.cw.mul q.last)

theorem jet_unique (p : Jet w₀ w₁ w₂ w₃) (q : Jet v₀ v₁ v₂ v₃) (e : ∀ t, w₀ t = v₀ t) :
    w₁ = v₁ ∧ w₂ = v₂ ∧ w₃ = v₃ := by
  obtain rfl := funext e
  have e₁ : w₁ = v₁ := funext fun t => (p.first t).unique (q.first t)
  subst v₁
  have e₂ : w₂ = v₂ := funext fun t => (p.second t).unique (q.second t)
  subst v₂
  exact ⟨rfl,rfl,funext fun t => (p.third t).unique (q.third t)⟩
end Products


#print axioms product_jet
#print axioms jet_unique
end Sharpness.Packing.Window
