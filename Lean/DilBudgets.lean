import DilUpper

/-! Simultaneous one-sided quadratic estimates for the optimizer and its Fourier transform. -/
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

theorem inv_window (hu : 1 ≤ u) (hh : u ≤ 3/2) :
    1/2 ≤ u⁻¹ ∧ u⁻¹ ≤ 1 ∧ (u⁻¹-1)^2 ≤ (u-1)^2 := by
  have hp : 0 < u := by linarith
  have hi := inv_le_one_of_one_le₀ hu
  have hl : 2-u ≤ u⁻¹ := by rw [← one_div,le_div_iff₀ hp];nlinarith [sq_nonneg (u-1)]
  refine ⟨by linarith,hi,?_⟩
  rw [← neg_sq,neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hi) (by linarith) _

theorem budget_right [DiscreteTopology J] [IsZLattice ℝ J] (hd : 5 ≤ d) (h : Reps J X s)
    (h₀ : 0 ∈ X) (hw : Witness P f X) (ha : DualApprox P.r f) (hl : hullZ X ≤ L) :
    Budget (𝓕 f) ((dual L):Set (Space d)) := by
  obtain ⟨H,hH,t,hv⟩ := core_exists J s P.hr
  obtain ⟨C,hC,hc⟩ := cost_upper hd h h₀ hw ha hv
  have hs : 1 ≤ (s.card:ℝ) := by exact_mod_cast (show 1 ≤ s.card from card_pos.mpr (h.nonempty h₀))
  refine ⟨H,C,hH,hC,fun u hu hu' K hk => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := inv_window hu hu'
  have hK (w) (h : w ∈ K) : w ∈ dual (hullZ X) ∧ w ≠ 0 := by
    obtain ⟨hw',hw''⟩ := hk w h
    exact ⟨fun x hx => dual_pair (L:=L) hw' (hl hx),norm_pos_iff.mp (hH.trans hw'')⟩
  have hh := cost_lower h h₀ hw ha hv (S:=∅) (by simp) hK h₁
  simp only [sum_empty,zero_add,inv_pow,inv_inv] at hh
  refine le_trans ?_ (hh.trans ((hc _ h₁ (by linarith)).trans
    (mul_le_mul_of_nonneg_left h₃ hC.le)))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hu))

theorem budgets (hd : 5 ≤ d) (h : Scene P f X L a b N n s) :
    Budget f ((mult L n):Set (Space d)) ∧ Budget (𝓕 f) ((dual L):Set (Space d)) := by
  let _ := h.ambient.discrete
  let _ := h.ambient.full
  let _ : NeZero n := ⟨h.pos.ne'⟩
  exact ⟨budget_left hd h.reps h.ambient.ar.rooted h.ambient.ar.witness h.ambient.approx,
    budget_right hd h.reps h.ambient.ar.rooted h.ambient.ar.witness h.ambient.approx h.ambient.inc⟩

#print axioms inv_window
#print axioms budget_right
#print axioms budgets
end Sharpness.Packing.Periodic.Dilation
