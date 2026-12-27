import FitTelescope

/-! A uniform finite-scale conclusion for the protected contact-length constraint. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace RigidPair
open Tangent
variable {Y : State d P} {v u : Space d} {a b t ε : ℝ}

def segment (Y : State d P) (v : Space d) :=
  ∫ z in ball (0 : Space d) (1/4), drift Y v v z

theorem eventually_large {Q : State d P → Prop}
    (h : ∀ X : ℕ → State d P, Tendsto (fun n => (X n).R) atTop atTop →
      (∀ n, Long (X n)) → ∀ᶠ n in (U : Filter ℕ), Q (X n)) :
    ∃ L : ℝ, 0 < L ∧ ∀ Y : State d P, Long Y → L ≤ Y.R → Q Y := by
  by_contra! hn
  choose X hx using fun n : ℕ => hn (n+1) (by positivity)
  have hr : Tendsto (fun n => (X n).R) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
      (fun n => (le_add_of_nonneg_right zero_le_one).trans (hx n).2.1)
      tendsto_natCast_atTop_atTop
  obtain ⟨n,he⟩ := (h X hr (fun n => (hx n).1)).exists
  exact (hx n).2.2 he

theorem uniform_segments (P : Params) (d : ℕ) (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ Y : State d P, Long Y → L ≤ Y.R →
      ∀ v : Space d, ‖v‖ ≤ 1/4 → segment Y v < ε :=
  eventually_large (Q:=fun Y : State d P => ∀ v : Space d, ‖v‖ ≤ 1/4 → segment Y v < ε)
    (fun X hr hx => macroscopic X hr hx he)

#print axioms uniform_segments
end RigidPair
end Sharpness.Packing.Rigid
