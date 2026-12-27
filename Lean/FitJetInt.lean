import FitJet

/-! Integral identities for the tangent predictor and its residual. -/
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

theorem repr_sq {g : Hilbert d} {f : Space d → Space d}
    (he : (fun z => g z) =ᵐ[volume] f) :
    Integrable (fun z => ‖f z‖^2) ∧ (∫ z, ‖f z‖^2) = ‖g‖^2 := by
  have h : MemLp f 2 volume := (Lp.memLp g).ae_eq he
  have hg : h.toLp f = g := Lp.ext ((h.coeFn_toLp).trans he.symm)
  exact ⟨(memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h,by rw [← L2norm h,hg]⟩

theorem Verr (i : Ix) (v : Space d) :
    Integrable (fun z => ‖V (X i.2) i z v‖^2) ∧
      (∫ z, ‖V (X i.2) i z v‖^2) = ‖D X i v‖^2 :=
  repr_sq (D_view i X v)

theorem err_int (i : Ix) (v : Space d) :
    Integrable (fun z => error (X i.2) i z v) ∧
      (∫ z, error (X i.2) i z v) = ‖D X i v - predictor X i v‖^2 := by
  refine repr_sq (g:=D X i v - predictor X i v) (f:=fun z => V (X i.2) i z v - A (X i.2) i z v) ?_
  exact (Lp.coeFn_sub _ _).trans ((D_view i X v).sub (predictor_view i X v))

theorem A_int (i : Ix) :
    Integrable (A2 (X i.2) i) ∧
      (∫ z, A2 (X i.2) i z) = d * ∑ j, ‖D X i (basis d j)‖^2 := by
  have hi (j : Fin d) (_ : j ∈ univ) := (Verr X i (basis d j)).1
  refine ⟨(integrable_finsetSum _ hi).const_mul _,?_⟩
  unfold A2
  rw [integral_const_mul,integral_finsetSum _ hi]
  exact congrArg (fun x : ℝ => d * x) (sum_congr rfl fun j _ => (Verr X i (basis d j)).2)

#print axioms err_int
#print axioms A_int
end Tangent
end Sharpness.Packing.Rigid
