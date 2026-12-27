import GeoODE

/-! A monotone energy for the spherical wave equation. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

def ν (d : ℕ) : ℝ := (d-1:ℝ)/2
def ell (d : ℕ) := ν d * (ν d - 1)
def D (d : ℕ) (t : ℝ) := t*t - ell d
def A (d : ℕ) (t : ℝ) := t^d/t
def J (e : Space d) (t : ℝ) := t * slope e t + ν d * wave e t
def action (e : Space d) (t : ℝ) := A d t * ((J e t)^2 / D d t + (wave e t)^2)

theorem dA (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (A d) (2 * ν d * A d t / t) t := by
  have h : t^d = t^(d-1)*t := by rw [← pow_succ,Nat.sub_add_cancel hd]
  unfold A ν
  convert (hasDerivAt_pow d t).div (hasDerivAt_id' t) ht.ne' using 1
  rw [h]
  field_simp

theorem dD (d : ℕ) (t : ℝ) : HasDerivAt (D d) (2*t) t := by
  simpa only [one_mul,mul_one,two_mul,D,Pi.mul_apply] using!
    (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).sub_const (ell d))

theorem dW (i : Fin d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (wave (frame d i)) ((J (frame d i) t - ν d * wave (frame d i) t) / t) t := by
  rw [J,add_sub_cancel_right,mul_div_cancel_left₀ _ ht.ne']
  exact dwave (unit i) t

theorem dJ (i : Fin d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (J (frame d i)) (((1-ν d) * J (frame d i) t -
      D d t * wave (frame d i) t) / t) t := by
  have h := ode i t
  unfold J D ell ν
  convert ((hasDerivAt_id' t).mul (dslope (unit i) t)).add
    ((dwave (unit i) t).const_mul ((d-1:ℝ)/2)) using 1
  field_simp
  linear_combination -4*t*h

theorem action_alg {t a w j q l n : ℝ} (ht : 0 < t) (hq : 0 < q)
    (h : q = t*t-l) :
    2*n*a/t * (j^2 / q + w^2) +
      a * ((2*j^(2-1)*(((1-n)*j-q*w)/t)*q - j^2*(2*t))/q^2 +
        2*w^(2-1)*((j-n*w)/t)) = -(2*l*a*j^2)/(t*q^2) := by
  norm_num
  field_simp
  rw [h]
  ring

theorem daction (i : Fin d) {t : ℝ} (ht : 0 < t) (hq : 0 < D d t) :
    HasDerivAt (action (frame d i))
      (-(2 * ell d * A d t * J (frame d i) t ^ 2) / (t * D d t ^ 2)) t := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Fin.pos i)
  unfold action
  convert (dA hd ht).mul ((((dJ i ht).pow 2).div (dD d t) hq.ne').add
    ((dW i ht).pow 2)) using 1
  symm
  simpa only [Nat.cast_ofNat,Pi.pow_apply,Pi.add_apply,Pi.div_apply] using! action_alg (a:=A d t) (w:=wave (frame d i) t)
    (j:=J (frame d i) t) (l:=ell d) (n:=ν d) ht hq rfl

#print axioms daction
end Sharpness.Packing.Angular
