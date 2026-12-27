import FitUniform

/-! Pointwise representatives of the Hilbert space predictor. -/
set_option autoImplicit false
set_option maxHeartbeats 230000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent
variable (Y : State d P) (i : Ix)

def V (z v : Space d) := N i • (Y.field (z+h i • v) - Y.field z)

def A (z : Space d) := columns (fun j => V Y i z (basis d j))

def A2 (z : Space d) := (d:ℝ) * ∑ j, ‖V Y i z (basis d j)‖^2

def error (z v : Space d) := ‖V Y i z v - A Y i z v‖^2

theorem A2_le (z : Space d) : ‖A Y i z‖^2 ≤ A2 Y i z := columns_sq _

theorem A2_nn (z : Space d) : 0 ≤ A2 Y i z := (sq_nonneg _).trans (A2_le Y i z)

theorem Vmeas : Measurable (Function.uncurry (V Y i)) := by
  have hh := Y.field_meas
  change Measurable (fun z : Space d × Space d =>
    N i • (Y.field (z.1+h i • z.2) - Y.field z.1))
  fun_prop

theorem error_meas : Measurable (Function.uncurry (error Y i)) := by
  let B := fun z : Space d × Space d => A Y i z.1 z.2
  have he : Measurable B := by
    simp only [B,A,columns_apply]
    refine Finset.measurable_fun_sum _ ?_
    intro j _
    have hh : Measurable (fun z : Space d × Space d => V Y i z.1 (basis d j)) :=
      by
        have hY := Y.field_meas
        unfold V
        fun_prop
    exact (show Continuous (fun z : Space d × Space d => ⟪basis d j,z.2⟫) by
      fun_prop).measurable.smul hh
  exact ((Vmeas Y i).sub he).norm.pow_const 2

variable (X : ℕ → State d P)
theorem D_view (x : Space d) :
    (fun z => D X i x z) =ᵐ[volume] fun z => V (X i.2) i z x := by
  let Y := X i.2
  unfold D State.orbit
  rw [← MemLp.toLp_sub,← MemLp.toLp_const_smul]
  refine (MemLp.coeFn_toLp _).trans ?_
  exact .of_forall (fun z => by simp [V])

theorem predictor_view (x : Space d) :
    (fun z => predictor X i x z) =ᵐ[volume] fun z => A (X i.2) i z x := by
  let g := fun j => ⟪basis d j,x⟫ • D X i (basis d j)
  have hj : ∀ j, (fun z => g j z) =ᵐ[volume]
      fun z => ⟪basis d j,x⟫ • V (X i.2) i z (basis d j) := by
    intro j
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [D_view i X (basis d j)] with z hz
    exact congrArg (fun v => ⟪basis d j,x⟫ • v) hz
  rw [predictor,columns_apply]
  refine (Lp.coeFn_finsetSum univ g).trans ?_
  filter_upwards [eventually_all.mpr hj] with z hz
  rw [Finset.sum_apply,A,columns_apply]
  exact sum_congr rfl fun j _ => hz j

#print axioms predictor_view
#print axioms error_meas
end Tangent
end Sharpness.Packing.Rigid
