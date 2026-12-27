import DilInterval

/-! A fifth-power cancellation converts the dilation estimate directly to a third absolute moment. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic.Dilation
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}


open Rigid HalfMass
open _root_.Sharpness.Packing.Periodic.Circle
variable {P : Params} {n m q N : ℕ}
variable {u v H M D C₀ : ℝ} {S K : Finset (Space d)}
variable {φ ψ : 𝓢(Space d,ℂ)}
variable {ρ : ℕ → ℝ} {A c : ℝ} {F : ℝ → ℝ}

def tailFactor (d : ℕ) (A : ℝ) := 2^(d+2) * 2 * (Real.sqrt A)^5

def weighted (d : ℕ) (F : ℝ → ℝ) (r : ℝ) := r^(d+2)*F r

theorem height (hd : 2 ≤ d) (hr : 0 < r) (hv : 0 < v) (hv' : v ≤ 1/2)
    (ha : (v*r)^2 ≤ A) (hb : 0 ≤ b) :
    v^4*(((1+v^2)*r)^(d+2)*b*(2*v*r)) ≤
      tailFactor d A * (r^(d-2)*b) := by
  have hv₁ : 1+v^2 ≤ 2 := by nlinarith
  have ha' : v*r ≤ Real.sqrt A := (Real.le_sqrt_of_sq_le ha)
  calc
    _ = (1+v^2)^(d+2) * 2 * (v*r)^5 * (r^(d-2)*b) := by
      rw [mul_pow,show r^(d+2) = r^(d-2)*r^4 by rw [← pow_add,show d-2+4=d+2 by omega]]
      ring
    _ ≤ _ := by unfold tailFactor;gcongr

theorem Stream.slice_le (h : Stream d ρ F A c) (hd : 2 ≤ d)
    (hv : v ∈ Set.Ioc (0:ℝ) (1/2)) (i : ℕ) :
    v^4 * slice ρ (fun r => ‖weighted d F r‖) i v ≤
      tailFactor d A * (ρ i^(d-2)*F ((1+v^2)*ρ i)) := by
  have hp := h.positive i
  have hf := h.nn ((1+v^2)*ρ i)
  rw [slice]
  by_cases he : v ∈ Set.Ioc 0 (stop ρ i)
  · rw [Set.indicator_of_mem he,weighted,sweep,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact height hd hp hv.1 hv.2
      ((pow_le_pow_left₀ (mul_pos hv.1 hp).le (mul_le_mul_of_nonneg_right he.2 hp.le) 2).trans
        (h.stop_bounds i).2.2.2) hf
  rw [Set.indicator_of_notMem he,mul_zero]
  unfold tailFactor
  positivity

theorem Stream.slice_sum (h : Stream d ρ F A c) (hd : 2 ≤ d)
    (hv : v ∈ Set.Ioc (0:ℝ) (1/2)) (I : Finset ℕ) :
    ∑ i ∈ I, slice ρ (fun r => ‖weighted d F r‖) i v ≤ tailFactor d A * c := by
  have hp : 0 < v := hv.1
  have he := h.bound (1+v^2) (by nlinarith) (by nlinarith [hv.2]) I
  rw [add_sub_cancel_left,← pow_mul] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < v^4)
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ I, tailFactor d A * (ρ i^(d-2)*F ((1+v^2)*ρ i)) :=
      sum_le_sum fun i _ => h.slice_le hd hv i
    _ ≤ tailFactor d A * (c*v^4) := by
      rw [← mul_sum];exact mul_le_mul_of_nonneg_left he (by unfold tailFactor;positivity)
    _ = _ := by ring

#print axioms height
#print axioms Stream.slice_le
#print axioms Stream.slice_sum
end Sharpness.Packing.Periodic.Dilation
