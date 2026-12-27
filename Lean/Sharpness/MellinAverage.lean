import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
namespace Sharpness.Mellin

open Real Set

private theorem from_deriv {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hn : ∀ t, 0 ≤ t → 0 ≤ f' t) (hzero : f 0 = 0) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ f u := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      exact hn x (interior_subset hx)
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) (show u ∈ Ici 0 from hu) hu
  rwa [hzero] at h

theorem arctan_le_argument {u : ℝ} (hu : 0 ≤ u) : arctan u ≤ u := by
  have h := from_deriv (f := fun t => t - arctan t)
    (f' := fun t => 1 - 1 / (1 + t ^ 2)) (fun t => (hasDerivAt_id t).sub (hasDerivAt_arctan t))
    (fun t _ => sub_nonneg.mpr (by
      rw [div_le_iff₀ (by positivity : 0 < 1 + t ^ 2)]
      nlinarith [sq_nonneg t])) (by simp) hu
  exact sub_nonneg.mp h

theorem arctan_lower {u : ℝ} (hu : 0 ≤ u) : u - u^3/3 ≤ arctan u := by
  have hd (t : ℝ) : HasDerivAt (fun x => arctan x - (x - x^3/3))
      (1 / (1+t^2) - (1-t^2)) t := by
    convert (hasDerivAt_arctan t).sub ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3)) using 1
    · funext x; simp
    · simp
  have h := from_deriv hd (fun t _ => sub_nonneg.mpr (by
    rw [le_div_iff₀ (by positivity : 0 < 1+t^2)]
    nlinarith [sq_nonneg (t^2)])) (by simp) hu
  exact sub_nonneg.mp h

noncomputable def A (u : ℝ) : ℝ :=
  1 - log (1 + u^2)/2 - u*(π/2-arctan u)

/-- The gap after subtracting the original strip expression from the quadratic bound. -/
noncomputable def gap (u : ℝ) : ℝ := log (1+u^2)/2 + u^2/2 - u*arctan u

theorem gap_deriv (u : ℝ) : HasDerivAt gap (u-arctan u) u := by
  have hsq := (hasDerivAt_id u).pow 2
  have hlog := ((hasDerivAt_const u (1 : ℝ)).add hsq).log (show (1 : ℝ) + u^2 ≠ 0 by positivity)
  have hp := (hlog.div_const 2).add (hsq.div_const 2)
  have h := hp.sub ((hasDerivAt_id u).mul (hasDerivAt_arctan u))
  convert h using 1
  · rfl
  · dsimp
    field_simp
    ring

theorem average_le {u : ℝ} (hu : 0 ≤ u) :
    A u ≤ 1 - π*u/2 + u^2/2 := by
  have hg := from_deriv gap_deriv
    (fun t ht => sub_nonneg.mpr (arctan_le_argument ht)) (by simp [gap]) hu
  unfold A
  unfold gap at hg
  linarith

/-- Reciprocal form: rewrite the reciprocal arctangent using its exact identity. -/
theorem average_inv_le {u : ℝ} (hu : 0 < u) :
    1-log (1+(1/u)^2)/2-(1/u)*arctan u ≤ 1-π/(2*u)+(1/u)^2/2 := by
  have h := average_le (show (0 : ℝ) ≤ 1/u by positivity)
  have hi : π/2-arctan (1/u) = arctan u := by
    rw [one_div, arctan_inv_of_pos hu]
    ring
  unfold A at h
  rw [hi] at h
  convert h using 1
  ring

theorem average_direct_reciprocal {u : ℝ} (hu : 0 < u) :
    1-log (1+u^2)/2-u*arctan (1/u) ≤ 1-π*u/2+u^2/2 := by
  rw [one_div, arctan_inv_of_pos hu]
  exact average_le hu.le

theorem average_witness : A 1 ≤ 1 - π/2 + 1/2 := by
  simpa using average_le (u := 1) (by norm_num)

theorem smaller_coefficient_false :
    ¬ A (1/10) ≤ 1 - π*(1/10)/2 + (49/100)*(1/10)^2 := by
  have hlog := log_le_sub_one_of_pos (x := 1+(1/10:ℝ)^2) (by positivity)
  have ha := arctan_lower (u := 1/10) (by norm_num)
  unfold A
  norm_num at hlog ha ⊢
  linarith

#print axioms arctan_le_argument
#print axioms arctan_lower
#print axioms gap_deriv
#print axioms average_le
#print axioms average_inv_le
#print axioms average_direct_reciprocal
#print axioms average_witness
#print axioms smaller_coefficient_false
end Sharpness.Mellin
