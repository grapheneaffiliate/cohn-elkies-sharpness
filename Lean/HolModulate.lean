import HolJoin

/-! Translation of a compact frequency test and modulation of the physical sum. -/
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

namespace Boundary
variable {z w u : ℂ} {H : ℂ → ℂ} {U : Set ℂ}

variable {e : Space d} {t s₁ : ℝ} {φ : 𝓢(Space d,ℂ)}

variable {D W C : ℝ} {m : Space d → Space d}

variable {h : Space d → ℂ} {v ξ : Space d}

def translated (hc : HasCompactSupport φ) (v : Space d) : 𝓢(Space d,ℂ) :=
  (hc.comp_homeomorph (Homeomorph.subRight v)).toSchwartzMap
    ((φ.smooth _).comp (contDiff_id.sub contDiff_const))

theorem translated_apply (hc : HasCompactSupport φ) (v x : Space d) :
    translated hc v x = φ (x-v) := rfl

theorem translated_compact (hc : HasCompactSupport φ) (v : Space d) :
    HasCompactSupport (translated hc v) := hc.comp_homeomorph (Homeomorph.subRight v)

theorem translated_support (hc : HasCompactSupport φ) {v x : Space d}
    (hx : x ∈ tsupport (translated hc v)) : x-v ∈ tsupport φ :=
  tsupport_comp_subset_preimage φ (continuous_id.sub continuous_const) hx

theorem translated_ft (hc : HasCompactSupport φ) (v x : Space d) :
    ft (translated hc v) x = ft φ x * phase v x := by
  rw [ft_integral,ft_integral,← integral_mul_const,
    ← integral_sub_right_eq_self (fun w => phase w x * φ w * phase v x) v]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  change phase w x * φ (w-v) = phase (w-v) x * φ (w-v) * phase v x
  rw [mul_right_comm (phase _ _),← phase_add_left,sub_add_cancel]

theorem signal_shift (hc : HasCompactSupport φ) (a : ℝ) (e : Space d) (X : Set (Space d)) :
    signal (ft φ) e X a = series X (ft (translated hc (a • e))) := by
  exact tsum_congr fun x : X => (term_real _ _ _ a).trans (translated_ft hc _ _).symm

def modulated (X : Set (Space d)) (φ : 𝓢(Space d,ℂ)) (ξ : Space d) :=
  series X (fun x => ft φ x * phase ξ x)

theorem spectral_signal (hs : Spectral h X) (ht : Spectral h Y) (hc : HasCompactSupport φ)
    (a : ℝ) (e ξ : Space d)
    (hp : ∀ w : Space d, w-(ξ+a • e) ∈ tsupport φ → 0 < (h w).re) :
    signal (ft (translated hc ξ)) e X a = signal (ft (translated hc ξ)) e Y a := by
  have hc' := translated_compact hc ξ
  have hk := translated_compact hc' (a • e)
  have hz : ∀ w ∈ tsupport (translated hc' (a • e)), 0 < (h w).re := by
    intro w hw
    apply hp
    rw [add_comm,← sub_sub]
    exact translated_support hc (translated_support hc' hw)
  rw [signal_shift hc',signal_shift hc',hs _ hk hz,ht _ hk hz]

#print axioms spectral_signal
end Boundary
end Sharpness.Packing.Horizon
