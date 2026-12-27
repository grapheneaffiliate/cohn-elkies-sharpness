import WinMono

/-! Differentiate the Fourier integral along arbitrary lines three times by domination. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem osc_deriv (ξ x e : Space d) (t : ℝ) :
    HasDerivAt (fun u => osc ξ (line x e u))
      (osc ξ (line x e t) * Sharpness.phase e ξ) t := by
  have h : HasDerivAt (fun u => Sharpness.phase (line x e u) ξ) (Sharpness.phase e ξ) t := by
    have he : (fun u => Sharpness.phase (line x e u) ξ) =
        (fun u : ℝ => Sharpness.phase x ξ + u * Sharpness.phase e ξ) := by
      funext u
      rw [line,Sharpness.phase,Sharpness.phase,Sharpness.phase,inner_add_right,real_inner_smul_right]
      push_cast
      ring
    rw [he]
    simpa only [Complex.ofReal_one,one_mul] using!
      (((hasDerivAt_id' t).ofReal_comp.mul_const (Sharpness.phase e ξ)).const_add
        (Sharpness.phase x ξ))
  simp only [osc_eq]
  exact h.cexp

theorem osc_step (e x ξ : Space d) (φ : Space d → ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => osc ξ (line x e u) * mono e φ n ξ)
      (osc ξ (line x e t) * mono e φ (n+1) ξ) t := by
  have h := (osc_deriv ξ x e t).mul_const (mono e φ n ξ)
  convert h using 1
  unfold mono
  rw [pow_succ]
  ring

theorem wave_int (hc : Continuous φ) (hi : Integrable φ) (x : Space d) :
    Integrable (fun ξ => osc ξ x * φ ξ) := by
  apply hi.norm.mono' (by unfold osc wave; fun_prop)
  refine Eventually.of_forall fun ξ => ?_
  rw [norm_mul,osc_norm,one_mul]

theorem Smooth.deriv (h : Smooth φ) (he : ‖e‖ ≤ 1) (hn : n < 3) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => jetVal e φ n (line x e u)) (jetVal e φ (n+1) (line x e t)) t := by
  simp only [jetVal,ft]
  have hc := mono_cont h.cont e n
  have hd := mono_cont h.cont e (n+1)
  have hi := h.mono_int he hn.le
  have hj := h.mono_int he (show n+1 ≤ 3 by omega)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u ξ => osc ξ (line x e u) * mono e φ n ξ)
    (F':=fun u ξ => osc ξ (line x e u) * mono e φ (n+1) ξ)
    (x₀:=t) (s:=Set.univ) univ_mem
    (.of_forall fun u => (wave_int hc hi _).aestronglyMeasurable) (wave_int hc hi _)
    (wave_int hd hj _).aestronglyMeasurable (.of_forall ?_) hj.norm
    (.of_forall fun ξ u _ => osc_step _ _ _ _ _ _)).2
  intro ξ u _
  rw [norm_mul,osc_norm,one_mul]


#print axioms osc_deriv
#print axioms Smooth.deriv
end Sharpness.Packing.Window
