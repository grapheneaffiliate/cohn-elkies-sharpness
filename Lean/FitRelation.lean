import FitCluster

/-! The quadratic term in the exact pair identity vanishes at the large scale. -/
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

variable {X : ℕ → State d P} {α : ℕ → ℝ} {w₁ w₂ : Space d}

theorem defect_limit (hr : Tendsto (fun n => (X n).R) atTop atTop)
    (he : ∀ n, Exact (X n) (α n)) {x y : ℕ → Space d}
    (hx : ∀ᶠ n in large, x n ∈ coreSet (X n))
    (hy : ∀ᶠ n in large, y n ∈ coreSet (X n)) :
    Tendsto (fun n => distortion (X n) (α n) (x n) (y n)) large (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L,_,hb⟩ := uniform_pairs P d hε
  filter_upwards [(hr.mono_left fine).eventually (eventually_ge_atTop L),hx,hy]
    with n hn h₁ h₂
  rw [dist_zero_right,Real.norm_eq_abs]
  exact hb _ _ (he n) hn _ h₁ _ h₂

def Related (X : ℕ → State d P) :=
  ∀ u w₁ v w₂, Realized X u w₁ → Realized X v w₂ → ⟪w₂-w₁,v-u⟫ = 0

theorem related (hr : Tendsto (fun n => (X n).R) atTop atTop)
    (he : ∀ n, Exact (X n) (α n)) : Related X := by
  intro u w₁ v w₂ hu hv
  obtain ⟨x,hx,hx₁,hx₂⟩ := hu
  obtain ⟨y,hy,hy₁,hy₂⟩ := hv
  have hl₁ := (hy₂.sub hx₂).inner (𝕜:=ℝ) (hy₁.sub hx₁)
  have hl₂ : Tendsto (fun n => (X n).R⁻¹ * α n) large (𝓝 0) := by
    have hh := hr.inv_tendsto_atTop.mono_left fine
    exact tendsto_const_nhds.squeeze' hh
      (.of_forall fun n => mul_nonneg (inv_nonneg.mpr (X n).pos.le) (he n).nonneg)
      (.of_forall fun n => mul_le_of_le_one_right (inv_nonneg.mpr (X n).pos.le) (he n).cap)
  have hl := hl₁.add (hl₂.mul ((hy₂.sub hx₂).norm.pow 2))
  rw [zero_mul,add_zero] at hl
  refine tendsto_nhds_unique hl ((defect_limit hr he hx hy).congr fun n => ?_)
  rw [distortion,location,location,scale,scale,← smul_sub,sub_sub_sub_cancel_right,
    real_inner_smul_right]
  ring

#print axioms related
end RigidPair
end Sharpness.Packing.Rigid
