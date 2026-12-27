import WinTile

/-! Joint continuity of the window by ordinary dominated convergence. -/
set_option autoImplicit false
set_option maxHeartbeats 78000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Window
open Periodic.Circle Periodic.Dilation Clamp
variable {d : ℕ} {x y z e ξ η : Space d} {f g h φ ψ : Space d → ℂ}
variable {r R a b s t u v c K C σ k ε δ L J B : ℝ} {m n : ℕ}


theorem osc_comp {X : Type} [TopologicalSpace X] {P Q : X → Space d}
    (hp : Continuous P) (hq : Continuous Q) :
    Continuous (fun u => osc (P u) (Q u)) :=
  by
    have hw : Continuous wave :=
      Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul (continuous_const (y:=(2:ℂ)*π*Complex.I)))
    have hi : Continuous (fun u => ⟪P u,Q u⟫) := hp.inner hq
    exact hw.comp hi.neg

theorem V_comp {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    (hf : Continuous f) (hi : Integrable f) {P Q : X → Space d}
    (hp : Continuous P) (hq : Continuous Q) :
    Continuous (fun u => V f (P u) (Q u)) := by
  let H := fun (u : X) (x : Space d) => conj (osc x (Q u)) * tile f (P u) x
  have hc (u : X) : Continuous (H u) := by
    have ho : Continuous (fun x : Space d => conj (osc x (Q u))) := by
      have ha : Continuous (fun x : Space d => osc x (Q u)) :=
        osc_comp (P:=fun x : Space d => x) (Q:=fun _ => Q u) continuous_id' continuous_const
      exact continuous_star.comp ha
    exact ho.mul (tile_cont hf (P u))
  have he (u : X) (x) : ‖H u x‖ ≤ ‖f x‖ := by
    unfold H
    rw [norm_mul,RCLike.norm_conj,osc_norm,one_mul]
    exact tile_le f (P u) x
  have hl (x : Space d) : Continuous (fun u => H u x) := by
    have hm : Continuous (fun u : X => conj (osc x (Q u))) := by
      have ha : Continuous (fun u => osc x (Q u)) := osc_comp (P:=fun _ => x) continuous_const hq
      exact continuous_star.comp ha
    have hv : Continuous (fun u : X => heat π (x-P u)) :=
      (heat_cont _).comp ((continuous_const (y:=x)).sub hp)
    exact hm.mul (continuous_const.mul (Complex.continuous_ofReal.comp hv))
  have h := continuous_of_dominated (F:=H)
    (fun u => (hc u).aestronglyMeasurable) (fun u => Eventually.of_forall (he u))
    hi.norm (Eventually.of_forall hl)
  simp only [V_apply,osc_neg]
  exact h

theorem V_cont (hf : Continuous f) (hi : Integrable f) :
    Continuous (fun u : Space d × Space d => V f u.1 u.2) :=
  V_comp hf hi continuous_fst continuous_snd


#print axioms V_comp
#print axioms V_cont
end Sharpness.Packing.Window
