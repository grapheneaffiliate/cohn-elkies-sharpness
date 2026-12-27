import HorSelection

/-! One global configuration carrying both the contact inequalities and the spectral identities. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

structure High (h : Space d → ℂ) : Prop where
  continuous : Continuous h
  radial : Function.IsRadial h
  support : ∀ B : ℝ, 0 < B → ∃ w : Space d, B < ‖w‖ ∧ 0 < (h w).re

structure Witness (P : Params) (f : Space d → ℂ) (X : Set (Space d)) : Prop where
  scale : LP d P.r = 1
  opt : IntegrableOptimizer P.r f
  high : High (𝓕 f)
  solid : Solid P.r f X Set.univ
  tests : Spectral (𝓕 f) X
  good : ∃ L : ℝ, 0 < L ∧ ∀ R a : ℝ, ∀ s : Finset (Space d),
    ContactPatch P.r R a f s → Good P s 0 (R-L)

theorem witness_of_equality (hd : 3 ≤ d) (hr : 0 < r)
    (he : density d r = ENNReal.ofReal (LP d r)) :
    5 ≤ d ∧ ∃ P : Params, P.r = unitRadius d ∧ ∃ (f : Space d → ℂ) (X : Set (Space d)),
      Witness P f X := by
  obtain ⟨hd',_,f,_,h,_,hg⟩ := equality_regular hd hr he
  have hu := unitRadius_pos d
  obtain ⟨X,hx,ht⟩ := solid_spectral (by omega) hu hg.opt hg.approx.approx hg.family
  obtain ⟨P,L,hp,_,hL,hp'⟩ := from_regular hu hg
  exact ⟨hd',P,hp,f,X,by rw [hp]; exact hg.normalized,by rw [hp]; exact hg.opt,
    ⟨h.optimizer.contHat,radial_fourier h.optimizer.radial,h.support⟩,
    by rwa [hp],ht,L,hL,by rw [hp];exact hp'⟩

namespace Witness
variable (h : Witness P f X)
include h

theorem sep : Separated P.r X := h.solid.sep

theorem frame (O : Orth d) (c : Space d) : Witness P f (move O c X) :=
  ⟨h.scale,h.opt,h.high,h.solid.global_move h.opt.radial O c,
    h.tests.move_frame h.high.radial O c,h.good⟩

theorem cover (x : Space d) : ∃ y ∈ X, dist x y < P.r :=
  h.solid.cover P.hr h.opt x

theorem views : ∃ L : ℝ, 0 < L ∧ ∀ R : ℝ, 0 < R →
    Good P (view X 0 R) 0 (R-L) := by
  obtain ⟨L,hL,hg⟩ := h.good
  exact ⟨L,hL,fun R hR => hg R (-1) _
    ((h.solid.mono (Set.subset_univ _)).patch P.hr h.opt hR)⟩

theorem zeros (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y) : f (x-y) = 0 :=
  h.opt.zeros _ (by rw [← dist_eq_norm];exact h.sep hx hy hn) (h.solid.persist x hx y hy hn)

theorem rooted : ∃ Y : Set (Space d), 0 ∈ Y ∧ Witness P f Y := by
  obtain ⟨x,hx,_⟩ := h.cover 0
  exact ⟨_,move_root (LinearIsometryEquiv.refl ℝ _) hx,h.frame _ _⟩

end Witness
#print axioms witness_of_equality
#print axioms Witness.views
end Sharpness.Packing.Horizon
