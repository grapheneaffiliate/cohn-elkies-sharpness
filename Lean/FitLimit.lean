import FitDifference

/-! Limits of difference quotient norms and their exact doubling law. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Metric Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real
namespace Sharpness.Packing.Rigid
open Angular Strain
variable {d : ℕ} {s : Finset (Space d)} {x y z c p : Space d} {R L B : ℝ}
variable {P : Params}

namespace Tangent
variable (X : ℕ → State d P)

def speed (x : Space d) (k : ℕ) :=
  (U : Filter ℕ).limUnder (fun n => ‖D X (k,n) x‖)

def rate (x : Space d) := ⨆ k, speed X x k

variable (hr : Tendsto (fun n => (X n).R) atTop atTop)
include hr

theorem bound_limit (x : Space d) (k : ℕ) :
    Tendsto (fun n => State.K P d * (‖x‖ + N (k,n) * (X n).R⁻¹)) (U : Filter ℕ)
      (𝓝 (State.K P d * ‖x‖)) := by
  simpa [N] using (((hr.inv_tendsto_atTop.mono_left fine).const_mul ((2:ℝ)^k)).const_add
    ‖x‖).const_mul (State.K P d)

theorem core_limit (x : Space d) (k : ℕ) :
    Tendsto (fun n => ‖D X (k,n) x‖) (U : Filter ℕ) (𝓝 (speed X x k)) := by
  refine lim_bdd (b:=State.K P d * ‖x‖+1) ?_
  filter_upwards [(bound_limit X hr x k).eventually
    (gt_mem_nhds (show State.K P d * ‖x‖ < State.K P d * ‖x‖+1 by linarith))] with n hn
  rw [abs_norm]
  exact (Dle X (k,n) x).trans hn.le

theorem speed_mono (x : Space d) : Monotone (speed X x) :=
  monotone_nat_of_le_succ fun k =>
    le_of_tendsto_of_tendsto (core_limit X hr x k) (core_limit X hr x (k+1))
      (.of_forall fun n => mono_norm X k n x)

theorem rate_limit (x : Space d) : Tendsto (speed X x) atTop (𝓝 (rate X x)) := by
  apply tendsto_atTop_ciSup (speed_mono X hr x)
  refine ⟨State.K P d * ‖x‖,?_⟩
  rintro _ ⟨k,rfl⟩
  exact le_of_tendsto_of_tendsto (core_limit X hr x k) (bound_limit X hr x k)
    (.of_forall fun n => Dle X (k,n) x)

theorem Dlimit (x : Space d) : Tendsto (fun i => ‖D X i x‖) both (𝓝 (rate X x)) :=
  twice (core_limit X hr x) (rate_limit X hr x)

theorem doubling (x : Space d) : rate X (x+x) = 2*rate X x := by
  have he (k : ℕ) : speed X (x+x) (k+1) = 2*speed X x k := by
    exact tendsto_nhds_unique (core_limit X hr (x+x) (k+1))
      (((core_limit X hr x k).const_mul 2).congr' (.of_forall fun n => (next_norm X k n x).symm))
  exact tendsto_nhds_unique ((rate_limit X hr (x+x)).comp (tendsto_add_atTop_nat 1))
    (((rate_limit X hr x).const_mul 2).congr' (.of_forall fun k => (he k).symm))

#print axioms doubling
end Tangent
end Sharpness.Packing.Rigid
