import HolBump

/-! Frequency coverage arbitrarily far from the initial open annuli. -/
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

def Detects (X Y : Set (Space d)) (L : ℝ) :=
  ∃ (δ : ℝ) (φ : 𝓢(Space d,ℂ)), Bump φ δ ∧
    ∀ ξ : Space d, ‖ξ‖ ≤ L → modulated X φ ξ = modulated Y φ ξ

theorem detection (hr : 0 < r) (hs : Separated r X) (ht : Separated r Y) (he : ‖e‖ = 1)
    (hd : 0 ≤ D) (hw : 0 < W) (hq : 0 < q) (hq' : q ≤ 1) (hqr : 2*q < r)
    (h₁ : Tail e X Y D W q) (h₂ : Tail e Y X D W q)
    (hh : High h) (hx : Spectral h X) (hy : Spectral h Y) (hl : 0 < L) :
    Detects X Y L := by
  obtain ⟨δ,hδ,hp⟩ := enter_annulus hh hl he
  obtain ⟨φ,hφ⟩ := bump d hδ
  have hc := hφ.compact
  refine ⟨δ,φ,hφ,fun ξ hξ => ?_⟩
  obtain ⟨a,ha⟩ := hp _ hξ
  have h₃ : ∀ᶠ t : ℝ in 𝓝 a,
      signal (ft (translated hc ξ)) e X t = signal (ft (translated hc ξ)) e Y t := by
    filter_upwards [ha] with t ht'
    refine spectral_signal hx hy hc _ _ _ (fun w hw' => ht' _ ?_)
    rw [← dist_zero_right]
    exact mem_closedBall.mp (hφ.supp hw')
  have h₄ := tails_equal hr hs ht he hd hw hq hq' hqr h₁ h₂ _ a h₃
  have heq : (ft (translated hc ξ) : Space d → ℂ) = fun x => ft φ x * phase ξ x :=
    funext (translated_ft hc ξ)
  rw [heq] at h₄
  exact h₄

theorem countable (hr : 0 < r) (hs : Separated r X) : Countable X := by
  have hu := Set.countable_iUnion (fun i : ℕ => (finite_view hr hs 0 i).countable)
  refine (hu.mono ?_).to_subtype
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
  exact Set.mem_iUnion.mpr ⟨n,hx,mem_closedBall.mpr hn.le⟩

#print axioms detection
end Boundary
end Sharpness.Packing.Horizon
