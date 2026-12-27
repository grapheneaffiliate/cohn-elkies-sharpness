import DilTenth

/-! The remaining alternative is a purely analytic condition on a nonzero radial Fourier pair. -/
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

structure Side (f g : Space d → ℂ) : Prop where
  cont : Continuous f
  int : Integrable f
  real : ∀ x, (f x).im = 0
  radial : Function.IsRadial f
  origin : f 0 = 1
  sign : ∃ r : ℝ, 0 < r ∧ ((∀ x, r ≤ ‖x‖ → (f x).re ≤ 0) ∨ (∀ x, 0 ≤ (f x).re))
  mom : Moments f
  hat : 𝓕 f = g

theorem Scene.sides (hd : 5 ≤ d) (h : Scene P f X L a b N n s) :
    Side f (𝓕 f) ∧ Side (𝓕 f) f := by
  obtain ⟨hm,hn⟩ := paired_moments hd h
  have hf := h.ambient.ar.witness.opt
  exact ⟨⟨hf.cont,hf.int,hf.real,hf.radial,hf.origin,⟨_,P.hr,.inl hf.tail⟩,hm,rfl⟩,
    ⟨hf.contHat,hf.intHat,hf.realHat,radial_fourier hf.radial,hf.originHat,
      ⟨1,one_pos,.inr hf.nonneg⟩,hn,hf.inversion⟩⟩

theorem analytic_alternative (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    (d = 8 ∨ d = 24) ∨
    (5 ≤ d ∧ ∃ f : Space d → ℂ, Side f (𝓕 f) ∧ Side (𝓕 f) f ∧ ShortPair f) := by
  rcases scene_of_equality hd hr he with hh|⟨h,P,f,X,L,a,b,N,n,s,_,hs,hp⟩
  · exact .inl hh
  exact .inr ⟨h,f,(Scene.sides h hs).1,(Scene.sides h hs).2,hp⟩

#print axioms Scene.sides
#print axioms analytic_alternative
end Sharpness.Packing.Periodic.Dilation
