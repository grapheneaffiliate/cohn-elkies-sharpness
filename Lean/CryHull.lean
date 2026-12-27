import CryDenom

/-! The integer hull of the chosen witness is itself a full lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform
namespace Sharpness.Packing.Horizon.Crystal
open Rigid RigidPair
variable {d : ℕ} {X Y Z : Set (Space d)} {s t : Finset (Space d)}
variable {x y z c p : Space d} {r R L M a b q ε : ℝ}
variable {f : Space d → ℂ} {O : Orth d} {P : Params}

open Horizon.Boundary Strain Decay
variable {A W D : ℝ}

variable {S T G : Motion d} {U V : Orth d} {K : ℝ}

theorem in_hull (h₀ : 0 ∈ X) (hx : x ∈ X) : x ∈ hullZ X := by
  simpa only [sub_zero] using sub_mem_hullZ hx h₀

theorem hull_sep (h : Witness P f X) (h₀ : 0 ∈ X) {n : ℕ} (hn : 0 < n)
    (hc : ScaledPeriods X n) : Separated (P.r / n) (hullZ X : Set (Space d)) := by
  intro x hx y hy hne
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : n • x ≠ n • y := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ]
    exact fun he => hne (smul_right_injective _ hp.ne' he)
  have he : P.r ≤ dist (n • x) (n • y) :=
    h.sep (period_mem h₀ (hc _ hx)) (period_mem h₀ (hc _ hy)) hi
  rw [dist_eq_norm,← smul_sub,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,
    Real.norm_of_nonneg hp.le,← dist_eq_norm] at he
  exact (div_le_iff₀' hp).mpr he

theorem hull_discrete (h : Witness P f X) (h₀ : 0 ∈ X) : DiscreteTopology (hullZ X) := by
  obtain ⟨n,hn,hc⟩ := clear_periods h h₀
  have hr := P.hr
  refine discreteTopology_iff_isOpen_singleton.mpr fun u => Metric.isOpen_singleton_iff.mpr ?_
  refine ⟨P.r/n,by positivity,?_⟩
  intro v hv
  apply Subtype.ext
  by_contra hn'
  exact (hull_sep h h₀ hn hc v.property u.property hn').not_gt hv

theorem hull_lattice (h : Witness P f X) (h₀ : 0 ∈ X) [DiscreteTopology (hullZ X)] :
    IsZLattice ℝ (hullZ X) := by
  constructor
  apply top_unique
  rw [← (period_cover h h₀).span]
  exact Submodule.span_mono (fun _ hy => in_hull h₀ (period_mem h₀ hy))

#print axioms hull_discrete
#print axioms hull_lattice
end Sharpness.Packing.Horizon.Crystal
