import DilThird

/-! The shell estimate supplies the full tenth moment already in dimension five. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Dilation
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}


open Rigid HalfMass
open _root_.Sharpness.Packing.Periodic.Circle
variable {P : Params} {n m q N : ℕ}
variable {u v H M D C₀ : ℝ} {S K : Finset (Space d)}
variable {φ ψ : 𝓢(Space d,ℂ)}
variable {ρ : ℕ → ℝ} {A c : ℝ} {F : ℝ → ℝ}

theorem decay_square (hd : 5 ≤ d) (hr : 1 ≤ r) (hv : 0 ≤ v)
    (hu : r^(d+2)*v ≤ c) : r^10 * v^2 ≤ c*(r^3*v) := by
  have hl := zero_le_one.trans hr
  have hp : r^7 * v ≤ c :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by omega : 7 ≤ d+2)) hv).trans hu
  calc
    _ = r^7 * v * (r^3*v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)

theorem Stream.tenth (h : Stream d ρ F A c) (hd : 5 ≤ d)
    (hf : ∀ x : Space d, F ‖x‖ = ‖f x‖) (hc : Continuous f) :
    Integrable (fun x : Space d => ‖x‖^10 * ‖f x‖^2) := by
  let g := fun x : Space d => ‖x‖^10 * ‖f x‖^2
  let S := closedBall (0:Space d) (ρ 0)
  have hg : Continuous g := by unfold g;fun_prop
  have hS : IntegrableOn g S := hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hT : IntegrableOn g Sᶜ := by
    apply ((h.third_space (by omega) hf).const_mul (2^(d+2) * (c*A^2))).integrableOn.mono'
      hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (show MeasurableSet Sᶜ from measurableSet_closedBall.compl)] with x hx
    have hr : ρ 0 ≤ ‖x‖ := le_of_not_ge (fun hh => hx (by rw [mem_closedBall,dist_zero_right];exact hh))
    have hp := h.point (by omega) hr
    rw [hf] at hp
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold g;positivity : 0 ≤ g x)]
    exact decay_square hd ((h.pos 0).trans hr) (norm_nonneg _) hp
  exact integrableOn_univ.mp (by simpa only [Set.union_compl_self] using hS.union hT)

structure Moments (f : Space d → ℂ) : Prop where
  third : Integrable (fun x : Space d => ‖x‖^3 * ‖f x‖)
  tenth : Integrable (fun x : Space d => ‖x‖^10 * ‖f x‖^2)

theorem moments (hd : 5 ≤ d) (hc : Continuous f) (hr : Function.IsRadial f)
    (hb : Budget f Y) (hs : Supply Y) : Moments f := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨ρ,F,A,c,hf,h⟩ := stream hc hr hb hs (Angular.unit i)
  exact ⟨h.third_space (by omega) hf,h.tenth hd hf hc⟩

theorem paired_moments (hd : 5 ≤ d) (h : Scene P f X L a b N n s) :
    Moments f ∧ Moments (𝓕 f) := by
  obtain ⟨hb,hb'⟩ := budgets hd h
  have hf := h.ambient.ar.witness.opt
  exact ⟨moments hd hf.cont hf.radial hb h.left,
    moments hd hf.contHat (radial_fourier hf.radial) hb' h.right⟩

#print axioms decay_square
#print axioms Stream.tenth
#print axioms moments
#print axioms paired_moments
end Sharpness.Packing.Periodic.Dilation
