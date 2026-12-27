import GeoDecay

/-! Uniform scaled derivatives up to order two for dimension at least five. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace FourierTransform Real
namespace Sharpness.Packing.Angular
variable {d : ℕ} {r : ℝ} {f : Space d → ℂ}

theorem wave_bounds (hd : 5 ≤ d) (i : Fin d) {t : ℝ} (ht : d+1 ≤ t) :
    |t^2 * wave (frame d i) t| ≤ Real.sqrt (action (frame d i) (d+1)) ∧
    |wave (frame d i) t| ≤ Real.sqrt (action (frame d i) (d+1)) ∧
    |J (frame d i) t| ≤ Real.sqrt (action (frame d i) (d+1)) := by
  have ht' : 1 ≤ t := by linarith
  have hp : 0 < t := by linarith
  have ha : t ^ 4 ≤ A d t := by
    rw [A, le_div_iff₀ hp,← pow_succ]
    exact pow_le_pow_right₀ ht' hd
  have hb : t ^ 2 ≤ A d t := (pow_le_pow_right₀ ht' (by decide : 2 ≤ 4)).trans ha
  have hc : 1 ≤ A d t := (one_le_pow₀ ht').trans hb
  have eqn (x y : ℝ) (h : x^2 ≤ y) : |x| ≤ Real.sqrt y :=
    (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt h)
  refine ⟨eqn _ _ ?_, eqn _ _ ?_, eqn _ _ ?_⟩
  · rw [mul_pow,← pow_mul]
    exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans (decay_wave hd i ht)
  · exact (le_mul_of_one_le_left (sq_nonneg _) hc).trans (decay_wave hd i ht)
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < t^2)
    refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
    rw [mul_comm (t^2)]
    exact decay_J hd i ht

theorem global_bounds (hd : 5 ≤ d) (i : Fin d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |t * slope (frame d i) t| ≤ C ∧ |t^2 * wave (frame d i) t| ≤ C := by
  let e := frame d i
  let T : ℝ := d+1
  let F := fun t : ℝ => |t * slope e t| + |t^2 * wave e t|
  have hf : Continuous F := by
    have hs : Continuous (slope e) := continuous_iff_continuousAt.mpr
      fun t => (dslope (unit i) t).continuousAt
    have hw : Continuous (wave e) := continuous_iff_continuousAt.mpr
      fun t => (dwave (unit i) t).continuousAt
    unfold F
    fun_prop
  have ht : 0 < T := by unfold T;positivity
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht.le) hf.continuousOn
  let B := Real.sqrt (action e T)
  refine ⟨1 + |F z| + (B + |ν d| * B),by unfold B;positivity,?_⟩
  intro t h
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have hbn : 0 ≤ |ν d| * B := by positivity
  rcases le_total T t with hT|hT
  · obtain ⟨h1,h2,h3⟩ := wave_bounds hd i hT
    have h4 : |t * slope e t| ≤ B + |ν d| * B := by
      rw [show t * slope e t = J e t - ν d * wave e t by unfold J;ring]
      exact (abs_sub _ _).trans (add_le_add h3
        (by rw [abs_mul];exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))
    exact ⟨h4.trans (le_add_of_nonneg_left (by positivity)),
      h1.trans ((le_add_of_nonneg_right hbn).trans (le_add_of_nonneg_left (by positivity)))⟩
  have hm : F t ≤ 1 + |F z| + (B + |ν d| * B) :=
    (hz (show t ∈ Set.Icc 0 T from ⟨h,hT⟩)).trans ((le_abs_self _).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))))
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hm,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hm⟩

theorem global_bend (hd : 5 ≤ d) (i : Fin d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → |t^2 * bend (frame d i) t| ≤ C := by
  obtain ⟨C,hC,h⟩ := global_bounds hd i
  refine ⟨|(d:ℝ)-1| * C + C,by positivity,?_⟩
  intro t ht
  have heq : t^2 * bend (frame d i) t =
      -((d-1:ℝ)*(t*slope (frame d i) t) + t^2*wave (frame d i) t) := by
    linear_combination t * ode i t
  rw [heq,abs_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h t ht).2)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h t ht).1 (abs_nonneg _)

#print axioms global_bounds
#print axioms global_bend
end Sharpness.Packing.Angular
