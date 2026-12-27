import SosCoord

/-! Applying the three-point bound at the prescribed separation. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Packing.CdLS
open scoped Real SchwartzMap FourierTransform RealInnerProductSpace
open SchwartzMap LineDeriv FourierTransform
variable {d : ℕ}

open HalfMass Finset
structure Rule (d : ℕ) (A B : ℤ) (p q : Row) (Y : Terms) : Prop where
  lo : 0 < iR A
  hi : 0 < iR B
  origin : 0 < iR (ent q 0)
  conjugate : dualOk d q p = true
  positive : ∀ x, 0 ≤ x → 0 ≤ spVal iR q x
  far : ∀ x, 0 ≤ x → iR B ≤ iR S * x → eval iR x p ≤ 0
  angular : kernelsOk d Y = true
  triple : ∀ {x y t : ℝ}, iR A ≤ iR S * x → iR A ≤ iR S * y →
    iR S * x ≤ iR B → iR S * y ≤ iR B → t*t ≤ x*y → iR A ≤ iR S * (x+y-t-t) →
    whole iR x y t Y < 0
  link : ∀ {x : ℝ}, 0 ≤ x → iR A ≤ iR S * x → iR S * x ≤ iR B →
    0 ≤ whole iR x x x Y →
    eval iR x p + 2 * iR rho * whole iR x 0 0 Y +
      Real.exp (-x) * iR rho * whole iR x x x Y ≤ 0

variable {A B : ℤ} {p q : Row} {Y : Terms}

theorem Rule.test (h : Rule d A B p q Y) : Feasible (wave d q) (radius B) :=
  wave_feasible h.positive h.origin h.conjugate fun x hx =>
    h.far _ (rad_nonneg x) (radius_lower hx)

theorem Rule.off (h : Rule d A B p q Y) {x y : Space d}
    (hx : radius A ≤ ‖x‖) (hy : radius A ≤ ‖y‖) (ht : radius A ≤ ‖x-y‖) :
    pairK B Y x y ≤ 0 := by
  have hu := radius_lower ht
  rw [tri_dist] at hu
  by_cases h₁ : ‖x‖ ≤ radius B
  · by_cases h₂ : ‖y‖ ≤ radius B
    · have hn := h.triple (radius_lower hx) (radius_lower hy)
        (radius_upper h.hi.le h₁) (radius_upper h.hi.le h₂) (cauchy x y) hu
      simp only [pairK,taper,ite_true, h₁, h₂]
      exact mul_nonpos_of_nonneg_of_nonpos rho_pos.le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le)
    · simp [pairK,taper,h₂]
  · simp [pairK,taper,h₁]

theorem Rule.center (h : Rule d A B p q Y) {x : Space d} (hx : radius A ≤ ‖x‖) :
    (wave d q x).re + (pairK B Y 0 x + (pairK B Y x 0 + pairK B Y x x)) ≤ 0 := by
  have h₀ : taper B (0 : Space d) = 1 := by
    simp [taper,(radius_pos h.hi).le,rad]
  by_cases hu : ‖x‖ ≤ radius B
  · have hd := Psd.diag (d:=d) (f:=fun a b t => whole iR a b t Y) (whole_psd h.angular) (coord x)
    rw [size_coord] at hd
    have ht := h.link (rad_nonneg x) (radius_lower hx) (radius_upper h.hi.le hu) hd
    have h' := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-rad x)).le ht
    have hr : rad (0 : Space d) = 0 := by simp [rad]
    have hτ : taper B x = Real.exp (-rad x) := by simp [taper,hu]
    simp only [wave_real h.conjugate,pairK,h₀,hτ,hr,inner_zero_left,inner_zero_right,
      mul_zero,real_inner_self_eq_norm_sq,show π*‖x‖^2 = rad x by rfl,whole_symm 0 (rad x)]
    linarith only [h']
  · have ht := h.test.tail x (le_of_not_ge hu)
    simpa [pairK,taper,hu] using ht

noncomputable def loss (p : Row) (Y : Terms) := eval iR 0 p + iR rho * whole iR 0 0 0 Y

theorem Rule.origin_value (h : Rule d A B p q Y) :
    (wave d q 0).re + pairK B Y (0 : Space d) 0 = loss p Y := by
  rw [wave_real h.conjugate]
  simp [pairK,taper,(radius_pos h.hi).le,rad,loss]

theorem Rule.sum (h : Rule d A B p q Y) (s : Finset (Space d))
    (hs : Separated (radius A) (s : Set (Space d))) :
    ∑ x ∈ s, ∑ y ∈ s, (wave d q (x-y)).re ≤ s.card * loss p Y := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [← h.origin_value]
  have hxy (y : Space d) (hy : y ∈ s) (hne : y ≠ x) : radius A ≤ ‖x-y‖ := by
    rw [← dist_eq_norm_sub];exact hs hx hy hne.symm
  have hc := local_bound s x hx (fun y => (wave d q (x-y)).re)
    (fun y z => pairK B Y (x-y) (x-z)) (pair_sum h.angular B x s)
  rw [sub_self] at hc
  apply hc
  · exact fun i hi hn => h.center (hxy i hi hn)
  · intro y hy ny z hz nz hn
    refine h.off (hxy y hy ny) (hxy z hz nz) ?_
    rw [sub_sub_sub_cancel_left,← dist_eq_norm_sub]
    exact hs hz hy hn.symm

theorem Rule.bound (h : Rule d A B p q Y) (hd : 0 < d) :
    density d (radius A) ≤ ENNReal.ofReal (loss p Y / (iR rho * iR (ent q 0))) := by
  have hl : 0 < loss p Y := by
    have hf := h.test.first_pos
    have hk := pair_sum h.angular B (0 : Space d) {0}
    simp only [sum_singleton,sub_self] at hk
    rw [← h.origin_value]
    exact add_pos_of_pos_of_nonneg hf hk
  have hb := density_energy hd (radius_pos h.hi) h.test hl h.sum
  rwa [wave_zero] at hb

#print axioms Rule.off
#print axioms Rule.center
#print axioms Rule.bound
end Sharpness.Packing.CdLS
