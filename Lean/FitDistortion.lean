import FitPositive

/-! Polarized length error is harmonic in each argument separately. -/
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

structure Exact (Y : State d P) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  cap : t ≤ 1
  eq : ∀ x ∈ Y.s, ∀ y ∈ Y.s, dist x y = P.r →
    ⟪Y.w x - Y.w y,x-y⟫ + t*‖Y.w x - Y.w y‖^2 = 0

theorem Exact.long (h : Exact Y t) : Long Y := by
  intro x hx y hy he
  rw [eq_neg_of_add_eq_zero_left (h.eq x hx y hy he),abs_neg,
    abs_of_nonneg (mul_nonneg h.nonneg (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) h.cap

def distortion (Y : State d P) (t : ℝ) (x y : Space d) :=
  Y.R⁻¹ * (⟪Y.w y-Y.w x,y-x⟫ + t*‖Y.w y-Y.w x‖^2)

theorem symm (Y : State d P) (t : ℝ) (x y : Space d) :
    distortion Y t x y = distortion Y t y x := by
  unfold distortion
  rw [norm_sub_rev (Y.w y)]
  simp only [inner_sub_left,inner_sub_right]
  ring

theorem change_edge (h : Exact Y t) (x : Space d)
    (hy : y ∈ Y.s) (hz : z ∈ contacts P.r Y.s y) :
    distortion Y t x y - distortion Y t x z = Y.R⁻¹ * (
      ⟪Y.w y-Y.w z,y-x⟫ + ⟪Y.w y-Y.w x,y-z⟫ +
      (2*t) * ⟪Y.w y-Y.w x,Y.w y-Y.w z⟫) := by
  have he := h.eq y hy z (mem_contacts.mp hz).1 (mem_contacts.mp hz).2
  have hn := norm_sub_sq_real (Y.w y-Y.w x) (Y.w y-Y.w z)
  rw [show Y.w y - Y.w x - (Y.w y - Y.w z) = Y.w z - Y.w x by abel] at hn
  unfold distortion
  rw [← mul_sub,hn]
  congr 1
  simp only [inner_sub_left,inner_sub_right] at he ⊢
  linarith only [he]

theorem Exact.harmonic (h : Exact Y t) (x : Space d) :
    Harmonic P.r Y.s (distortion Y t x) Y.p (6*Y.R) := by
  intro y hy
  have hw := Y.harmonic _ hy
  have hb : ∑ z ∈ contacts P.r Y.s y, (y-z) = 0 := Y.good.balance _ hy
  unfold HarmonicAt at hw ⊢
  rw [sum_congr rfl (fun z hz => change_edge h x (in_window.mp hy).1 hz),← mul_sum,
    sum_add_distrib,sum_add_distrib,← mul_sum,← sum_inner,← _root_.inner_sum,← _root_.inner_sum,
    hw,hb]
  simp

theorem diff_norm (hx : x ∈ nearSet Y) (hy : y ∈ nearSet Y) : ‖Y.w y - Y.w x‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith only [Y.bound x (near_large Y hx),Y.bound y (near_large Y hy)])

theorem bound_lin (hx : x ∈ nearSet Y) (hy : y ∈ nearSet Y) :
    |lin Y x y| ≤ 1 := by
  have h : ‖scale Y x y‖ ≤ 1/2 := by
    rw [scale_norm,div_le_iff₀ Y.pos]
    linarith only [Y.pos,(in_window.mp hx).2,(in_window.mp hy).2,dist_triangle y Y.p x,
      dist_comm Y.p x]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (diff_norm hx hy) h
    (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem compare_lin (e : Exact Y t) (hx : x ∈ nearSet Y) (hy : y ∈ nearSet Y) :
    |distortion Y t x y| ≤ |lin Y x y| + 4/Y.R := by
  have hr := Y.pos
  have ht := e.nonneg
  have hh : distortion Y t x y = lin Y x y + t*‖Y.w y-Y.w x‖^2 / Y.R := by
    rw [distortion,lin,scale,real_inner_smul_right]
    ring
  rw [hh]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  rw [abs_of_nonneg (by positivity : 0 ≤ t*‖Y.w y-Y.w x‖^2 / Y.R)]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (sq_nonneg _) e.cap).trans (by
      exact (pow_le_pow_left₀ (norm_nonneg _) (diff_norm hx hy) 2).trans (by norm_num))) hr.le

#print axioms Exact.harmonic
#print axioms compare_lin
end RigidPair
end Sharpness.Packing.Rigid
