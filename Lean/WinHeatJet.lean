import WinHeatLine

/-! The first three derivatives of the Gaussian along the scaled line. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def H₁ (e x : Space d) := velocity e x * heat π x
def H₂ (e x : Space d) := (velocity e x ^ 2 + accel e) * heat π x
def H₃ (e x : Space d) := (velocity e x ^ 3 + 3*velocity e x*accel e) * heat π x

theorem heat_jet (x e : Space d) :
    Jet (fun t => heat π (line x e t)) (fun t => H₁ e (line x e t))
      (fun t => H₂ e (line x e t)) (fun t => H₃ e (line x e t)) := by
  refine ⟨dheat x e,?_,?_,?_⟩
  · intro t
    have hh := (dvel x e t).mul (dheat x e t)
    convert hh using 1
    · rfl
    unfold H₂
    ring
  · intro t
    have hh := (((dvel x e t).pow 2).add_const (accel e)).mul (dheat x e t)
    convert hh using 1
    · rfl
    simp only [Pi.pow_apply]
    unfold H₃
    ring
  have hc : Continuous (fun t => velocity e (line x e t)) :=
    continuous_iff_continuousAt.mpr (fun t => (dvel x e t).continuousAt)
  have hh : Continuous (fun t => heat π (line x e t)) :=
    continuous_iff_continuousAt.mpr (fun t => (dheat x e t).continuousAt)
  exact ((hc.pow 3).add ((continuous_const.mul hc).mul continuous_const)).mul hh

theorem shifted_jet (x e y : Space d) :
    Jet (fun t => heat π (line x e t-y)) (fun t => H₁ e (line x e t-y))
      (fun t => H₂ e (line x e t-y)) (fun t => H₃ e (line x e t-y)) := by
  have hl (t : ℝ) : line x e t-y = line (x-y) e t := by rw [line,add_sub_right_comm,line]
  simp only [hl]
  exact heat_jet _ _


#print axioms heat_jet
#print axioms shifted_jet
end Sharpness.Packing.Window
