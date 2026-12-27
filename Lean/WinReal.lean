import WinDiff

/-! A real Fourier output has real directional derivatives, with a continuous jet on every line. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


def D (e : Space d) (φ : Space d → ℂ) (n : ℕ) (x : Space d) := (jetVal e φ n x).re

theorem Smooth.cD (h : Smooth φ) (he : ‖e‖ ≤ 1) (hn : n ≤ 3) :
    Continuous (D e φ n) := Complex.continuous_re.comp (h.continuous he hn)

theorem d_re {F : ℝ → ℂ} {z : ℂ} (h : HasDerivAt F z t) :
    HasDerivAt (fun u => (F u).re) z.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem d_im {F : ℝ → ℂ} {z : ℂ} (h : HasDerivAt F z t) (hr : ∀ u, (F u).im = 0) :
    z.im = 0 := by
  have him : HasDerivAt (fun u => (F u).im) z.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  simp only [hr] at him
  exact him.unique (hasDerivAt_const _ _)

theorem Smooth.real (h : Smooth φ) (he : ‖e‖ ≤ 1) (hr : ∀ x, (𝓕 φ x).im = 0)
    (hn : n ≤ 3) (x : Space d) : (jetVal e φ n x).im = 0 := by
  induction n generalizing x with
  | zero => rw [jetVal_zero,hr]
  | succ n ih =>
    simpa only [line,zero_smul,add_zero] using
      d_im (h.deriv he (n:=n) (by omega) x 0) (fun _ => ih (by omega) _)

theorem Smooth.jet (h : Smooth φ) (he : ‖e‖ ≤ 1) (x : Space d) :
    Jet (fun t => D e φ 0 (line x e t)) (fun t => D e φ 1 (line x e t))
      (fun t => D e φ 2 (line x e t)) (fun t => D e φ 3 (line x e t)) := by
  refine ⟨fun t => d_re (h.deriv he (n:=0) (by decide) x t),
    fun t => d_re (h.deriv he (n:=1) (by decide) x t),
    fun t => d_re (h.deriv he (n:=2) (by decide) x t),?_⟩
  exact (h.cD he le_rfl).comp (show Continuous (line x e) by unfold line;fun_prop)

theorem regular (h : Side f g) : Smooth f := ⟨h.cont,h.int,h.mom.third⟩


#print axioms Smooth.real
#print axioms Smooth.jet
#print axioms regular
end Sharpness.Packing.Window
