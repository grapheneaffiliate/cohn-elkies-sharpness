import HolSeries

/-! Cancellation on paired negative tails gives a holomorphic difference up to the boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

variable {e : Space d} {t s₁ : ℝ} {φ : 𝓢(Space d,ℂ)}

variable {D W C : ℝ} {m : Space d → Space d}

structure Pairing (e : Space d) (X Y Z : Set (Space d)) (m : Space d → Space d)
    (b M D : ℝ) : Prop where
  width : 0 < b
  size : 0 < M
  depth : 0 ≤ D
  sub : Z ⊆ X
  sub' : m '' Z ⊆ Y
  inj : Set.InjOn m Z
  negative : ∀ x ∈ Z, ⟪e,x⟫ ≤ 0
  near : ∀ x ∈ Z, dist x (m x) ≤ 1
  fast : ∀ x ∈ Z, growth b (1-⟪e,x⟫)*dist x (m x) ≤ M
  left : ∀ x ∈ X \ Z, -D ≤ ⟪e,x⟫
  right : ∀ y ∈ Y \ m '' Z, -D ≤ ⟪e,y⟫

theorem sub_sep (h : Separated r X) (hy : Y ⊆ X) : Separated r Y :=
  fun _ hx _ hy' => h (hy hx) (hy hy')

theorem signal_split (hr : 0 < r) (hs : Separated r X) (hz : Z ⊆ X)
    (φ : 𝓢(Space d,ℂ)) (e : Space d) (a : ℝ) :
    signal φ e (X \ Z) a = signal φ e X a - signal φ e Z a := by
  let g := fun x => term φ e x a
  have hx := (summable_subtype_iff_indicator (s:=X) (f:=g)).mp (term_summable hr hs φ e a)
  have hy := (summable_subtype_iff_indicator (s:=Z) (f:=g)).mp
    (term_summable hr (sub_sep hs hz) φ e a)
  change (∑' x : ↥(X \ Z), g x) = (∑' x : X, g x) - ∑' x : Z, g x
  rw [_root_.tsum_subtype,_root_.tsum_subtype,_root_.tsum_subtype,Set.indicator_sdiff hz,
    ← hx.tsum_sub hy]
  rfl

def paired (φ : 𝓢(Space d,ℂ)) (e : Space d) (Z : Set (Space d))
    (m : Space d → Space d) (z : ℂ) :=
  ∑' x : Z, (term φ e x z - term φ e (m x) z)

theorem paired_real (hr : 0 < r) (hs : Separated r Z) (ht : Separated r (m '' Z))
    (hi : Set.InjOn m Z) (φ : 𝓢(Space d,ℂ)) (e : Space d) (a : ℝ) :
    paired φ e Z m a = signal φ e Z a - signal φ e (m '' Z) a := by
  let E := Equiv.Set.imageOfInjOn m Z hi
  have hh := (term_summable hr ht φ e a).comp_injective (i:=⇑E) E.injective
  change Summable (fun x : Z => term φ e (m x) a) at hh
  unfold paired signal
  rw [(term_summable hr hs φ e a).tsum_sub hh,
    ← E.tsum_eq (fun y : (m '' Z) => term φ e y a)]
  rfl

theorem Pairing.extend (h : Pairing e X Y Z m b M D) (hr : 0 < r)
    (hx : Separated r X) (hy : Separated r Y) (he : ‖e‖ = 1) (φ : 𝓢(Space d,ℂ)) :
    ∃ H : ℂ → ℂ, OnStrip b H ∧ ∀ a : ℝ, H a = signal φ e X a - signal φ e Y a := by
  have hz := sub_sep hx h.sub
  have hz' := sub_sep hy h.sub'
  have hp : OnStrip b (paired φ e Z m) := by
    refine weighted_series hr hz (fun x z => term φ e x z-term φ e (m x) z)
      (fun _ _ => (term_diff _ _ _).sub (term_diff _ _ _)) ?_
    intro L hl
    obtain ⟨C,hC,hB⟩ := paired_bound φ he b hl h.size
    exact ⟨C,hC,fun x hx => hB x (m x) (h.negative _ hx) (h.near _ hx) (h.fast _ hx)⟩
  have hu := on_upper hr (sub_sep hx Set.sdiff_subset) φ h.depth h.left b
  have hv := on_upper hr (sub_sep hy Set.sdiff_subset) φ h.depth h.right b
  refine ⟨_,(hp.add hu).sub hv,fun a => ?_⟩
  rw [paired_real hr hz hz' h.inj,signal_split hr hx h.sub,signal_split hr hy h.sub']
  abel

#print axioms Pairing.extend
end Boundary
end Sharpness.Packing.Horizon
