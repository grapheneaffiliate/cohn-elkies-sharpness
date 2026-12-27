import LpoTest

/-! Compact truncation preserves the value at the origin and costs arbitrarily little mass. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
open Function Filter MeasureTheory Metric
open scoped Topology FourierTransform SchwartzMap RealInnerProductSpace ENNReal ContDiff
namespace Sharpness.Packing.Extension
open HalfMass
variable {d : ℕ} {r R t : ℝ} {f : Space d → ℂ}

theorem dc (h : Integrable f) : (𝓕 f 0).re = ∫ x, (f x).re := by
  rw [zero_transform]
  exact (integral_re h).symm

/-- The loss in the integral is paid entirely inside the sign radius. -/
theorem dc_price (h : Test r f) {η : ℝ} (he : 0 < η) (u : 𝓢(Space d,ℂ))
    (hu : Feasible u R) (hu0 : (u 0).re = 1) (hp : ∀ x, 0 ≤ (u x).re)
    (hc : ∀ x, ‖x‖ < r → 1-η ≤ (u x).re) :
    (𝓕 f 0).re - η * (∫ x, ‖f x‖) ≤ (𝓕 (fun x => f x * u x) 0).re := by
  have ho : Outside R (fun x => f x * u x) := by
    intro x hx
    exact mul_eq_zero_of_right _ (Cutoff_outside hu hp _ hx)
  have hi : Integrable (fun x => f x * u x) := (h.cont.mul u.continuous).integrable_of_hasCompactSupport (μ:=volume) ho.compact
  have hi' := h.int.norm.const_mul η
  have hfr : Integrable (fun x => (f x).re) := h.int.re
  have hpr : Integrable (fun x => (f x * u x).re) := hi.re
  rw [dc h.int,dc hi,← integral_const_mul,← integral_sub hfr hi']
  refine integral_mono (hfr.sub hi') hpr ?_
  intro x
  change (f x).re - η * ‖f x‖ ≤ (f x * u x).re
  rw [Complex.mul_re,h.real,zero_mul,sub_zero]
  have hu1 : (u x).re ≤ 1 :=
    (Complex.re_le_norm _).trans ((finite_linf hu x).trans_eq hu0)
  rcases le_or_gt (f x).re 0 with hx | hx
  · have hb : (f x).re ≤ (f x).re * (u x).re := by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hu1 hx
    exact (sub_le_self _ (mul_nonneg he.le (norm_nonneg _))).trans hb
  have hx' : ‖x‖ < r := lt_of_not_ge (fun xh => hx.not_ge (h.tail x xh))
  have hl := mul_le_mul_of_nonneg_left (hc x hx') hx.le
  nlinarith only [hl,mul_le_mul_of_nonneg_left (Complex.re_le_norm (f x)) he.le]

theorem product_outside {u : 𝓢(Space d,ℂ)} (hu : Feasible u R) (hp : ∀ x, 0 ≤ (u x).re)
    (f : Space d → ℂ) : Outside R (fun x => f x * u x) := by
  intro x hx
  exact mul_eq_zero_of_right _ (Cutoff_outside hu hp _ hx)

#print axioms dc
#print axioms dc_price
#print axioms product_outside

end Sharpness.Packing.Extension
