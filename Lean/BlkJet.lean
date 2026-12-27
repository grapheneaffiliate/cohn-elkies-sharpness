import BlkWirtinger

/-! The nonnegative remainder on a clamped interval controls a first-order differential expression. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
open Filter MeasureTheory Finset
open scoped Topology Real
namespace Sharpness.Packing.Clamp
open Periodic.Circle
variable {a b c t x y z A B D H L K R ε δ k u v : ℝ}
variable {f g h F G w j : ℝ → ℝ}

structure Jet (w f g h : ℝ → ℝ) : Prop where
  first : ∀ t, HasDerivAt w (f t) t
  second : ∀ t, HasDerivAt f (g t) t
  third : ∀ t, HasDerivAt g (h t) t
  last : Continuous h

def Pin (w f : ℝ → ℝ) (t : ℝ) := w t = 0 ∧ f t = 0

def rest (f h : ℝ → ℝ) (k : ℝ) := fun t => h t + k*f t

def defect (g h : ℝ → ℝ) (k a b : ℝ) := energy h a b - k*energy g a b

namespace Jet
variable (p : Jet w f g h)
include p

theorem cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (p.first x).continuousAt
theorem cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (p.second x).continuousAt
theorem cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (p.third x).continuousAt
theorem cr (k : ℝ) : Continuous (rest f h k) := p.last.add (continuous_const.mul p.cf)

theorem wire (ha : Pin w f a) (hb : Pin w f b) (hab : a < b) :
    (freq (b-a))^2 * energy f a b ≤ energy g a b := by
  apply wirtinger p.cf p.cg p.second hab (hb.2.trans ha.2.symm)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => p.first t)
    (p.cf.intervalIntegrable _ _),ha.1,hb.1,sub_zero]

theorem rest_identity (ha : Pin w f a) (hb : Pin w f b) (k : ℝ) :
    energy (rest f h k) a b =
      defect g h k a b - k*(energy g a b - k*energy f a b) := by
  have he : (∫ x in a..b, f x * h x) = -energy g a b := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => p.second t)
      (fun t _ => p.third t) (p.cg.intervalIntegrable _ _) (p.last.intervalIntegrable _ _),
      ha.2,hb.2,zero_mul,zero_mul,sub_zero,zero_sub]
    simp only [energy,sq]
  have hv (x : ℝ) :
      rest f h k x ^ 2 = h x ^ 2 + 2*k*(f x*h x) + k^2*(f x ^ 2) := by unfold rest;ring
  have hi : IntervalIntegrable (fun x => h x ^ 2) volume a b := (p.last.pow 2).intervalIntegrable (μ:=volume) a b
  have hj : IntervalIntegrable (fun x => 2*k*(f x*h x)) volume a b := ((p.cf.mul p.last).intervalIntegrable (μ:=volume) a b).const_mul (2*k)
  have hl : IntervalIntegrable (fun x => k^2*(f x ^ 2)) volume a b := ((p.cf.pow 2).intervalIntegrable (μ:=volume) a b).const_mul (k^2)
  unfold energy
  simp_rw [hv]
  rw [intervalIntegral.integral_add (hi.add hj) hl, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,he]
  unfold defect energy
  ring

theorem lower (ha : Pin w f a) (hb : Pin w f b) (hab : a < b)
    (hk : 0 ≤ k) (hK : k ≤ (freq (b-a))^2) :
    energy (rest f h k) a b ≤ defect g h k a b := by
  rw [p.rest_identity ha hb]
  exact sub_le_self _ (mul_nonneg hk (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hK
    (energy_nonneg f hab.le)).trans (p.wire ha hb hab))))

theorem interval (ha : Pin w f a) (hb : Pin w f b) (hab : a < b) :
    (freq (b-a))^2 * energy g a b ≤ energy h a b := by
  exact sub_nonneg.mp ((energy_nonneg _ hab.le).trans (p.lower ha hb hab (sq_nonneg _) le_rfl))

end Jet

#print axioms Jet.wire
#print axioms Jet.rest_identity
#print axioms Jet.lower
#print axioms Jet.interval
end Sharpness.Packing.Clamp
