import HorWitness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! A boundary uniqueness estimate by taking powers of a pole outside a bounded domain. -/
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

theorem attenuate (hb : Bornology.IsBounded U) (hh : DiffContOnCl ℂ H U)
    (hu : u ∉ closure U) (hr : 0 < r) (hm : 0 ≤ M)
    (hM : ∀ v ∈ closure U, ‖H v‖ ≤ M)
    (he : ∀ v ∈ frontier U, H v = 0 ∨ r ≤ dist v u)
    (hz : z ∈ closure U) (n : ℕ) :
    ‖H z‖ ≤ M*(dist z u / r)^n := by
  let g (v : ℂ) := H v / (v-u)^n
  have ha (v : ℂ) (hv : v ∈ closure U) : v-u ≠ 0 :=
    sub_ne_zero.mpr (fun e => hu (e ▸ hv))
  have hd : DiffContOnCl ℂ g U := by
    constructor
    · exact hh.differentiableOn.div ((differentiableOn_id.sub (differentiableOn_const u)).pow n)
        (fun v hv => pow_ne_zero _ (ha v (subset_closure hv)))
    exact hh.continuousOn.div ((continuousOn_id.sub continuousOn_const).pow n)
      (fun v hv => pow_ne_zero _ (ha v hv))
  have hf (v : ℂ) (hv : v ∈ frontier U) : ‖g v‖ ≤ M/r^n := by
    unfold g
    rcases he v hv with h|h
    · rw [h,zero_div,norm_zero]
      positivity
    rw [norm_div,norm_pow,← dist_eq_norm]
    exact (div_le_div_of_nonneg_right (hM _ (frontier_subset_closure hv)) (by positivity)).trans
      (div_le_div_of_nonneg_left hm (by positivity) (pow_le_pow_left₀ hr.le h n))
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hd hf hz
  have hp : 0 < dist z u := dist_pos.mpr (sub_ne_zero.mp (ha z hz))
  unfold g at h
  rw [norm_div,norm_pow,← dist_eq_norm,div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by rw [div_pow];ring)

theorem arc_vanish (hb : Bornology.IsBounded U) (hh : DiffContOnCl ℂ H U)
    (hu : u ∉ closure U) (hr : 0 < r)
    (he : ∀ v ∈ frontier U, H v = 0 ∨ r ≤ dist v u)
    (hz : z ∈ U) (ha : dist z u < r) : H z = 0 := by
  obtain ⟨C,hC⟩ := (isCompact_of_isClosed_isBounded isClosed_closure
    hb.closure).exists_bound_of_continuousOn hh.continuousOn
  have hc := (norm_nonneg _).trans (hC z (subset_closure hz))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg dist_nonneg hr.le)
    ((div_lt_one hr).mpr ha)).const_mul C
  rw [mul_zero] at ht
  exact norm_le_zero_iff.mp (ge_of_tendsto ht (Eventually.of_forall
    (attenuate hb hh hu hr hc hC he (subset_closure hz))))

#print axioms arc_vanish
end Boundary
end Sharpness.Packing.Horizon
