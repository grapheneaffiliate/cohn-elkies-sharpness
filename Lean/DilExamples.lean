import DilEndpoint
import CirExamples

/-! The two sharp dimensions each realize both analytic sides with the derived moments. -/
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

theorem sides_realized (hd : d = 8 ∨ d = 24) :
    ∃ f : Space d → ℂ, Side f (𝓕 f) ∧ Side (𝓕 f) f := by
  obtain ⟨P,f,X,L,a,b,N,n,s,_,hs⟩ := supply_examples hd
  exact ⟨f,Scene.sides (by omega) hs⟩

theorem eight_moments :
    ∃ f : Space 8 → ℂ, f 0 = 1 ∧ Moments f ∧ Moments (𝓕 f) := by
  obtain ⟨f,hf,hg⟩ := sides_realized (d:=8) (.inl rfl)
  exact ⟨f,hf.origin,hf.mom,hg.mom⟩

theorem twentyfour_moments :
    ∃ f : Space 24 → ℂ, f 0 = 1 ∧ Moments f ∧ Moments (𝓕 f) := by
  obtain ⟨f,hf,hg⟩ := sides_realized (d:=24) (.inr rfl)
  exact ⟨f,hf.origin,hf.mom,hg.mom⟩

#print axioms sides_realized
#print axioms eight_moments
#print axioms twentyfour_moments
end Sharpness.Packing.Periodic.Dilation
