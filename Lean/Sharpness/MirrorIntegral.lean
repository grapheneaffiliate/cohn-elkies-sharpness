import Sharpness.LargeInversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Exact integral of the fifth-power majorant. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Sharpness.Mellin.Mirror
open MeasureTheory Filter Set
open scoped Topology

def wave (A x : ℝ) := A*|x|/(1+A*x^2)^5

private def primitive (A x : ℝ) := (-1/8)/(1+A*x^2)^4

variable {A : ℝ}
theorem wave_nonneg (hA : 0 < A) (x : ℝ) : 0 ≤ wave A x := by
  unfold wave
  positivity

private theorem derive (hA : 0 < A) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (primitive A) (wave A x) x := by
  have hp : 0 < 1 + A*x^2 := by positivity
  have hu : HasDerivAt (fun y : ℝ => 1+A*y^2) (A*(2*x)) x := by
    simpa using ((((hasDerivAt_id' x).pow 2).const_mul A).const_add (1:ℝ))
  have h := (hasDerivAt_const x (-1/8 : ℝ)).div (hu.pow 4) (by change (1 + A*x^2)^4 ≠ 0; positivity)
  unfold primitive wave
  rw [abs_of_nonneg hx]
  convert! h using 1
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

private theorem wave_half (hA : 0 < A) :
    IntegrableOn (wave A) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), wave A x) = 1/8 := by
  have h : Tendsto (primitive A) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    have h2 : Tendsto (fun x : ℝ => 1+A*x^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop hA)
    exact (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp h2
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (primitive A) (wave A x) x := fun _ hx => derive hA hx
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => wave_nonneg hA _) h
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi h]
  norm_num [primitive]

theorem wave_integral (hA : 0 < A) :
    Integrable (wave A) ∧ (∫ x : ℝ, wave A x) = 1/4 := by
  obtain ⟨hi,hv⟩ := wave_half hA
  have hn : (∫ x in Iic (0:ℝ), wave A x) = 1/8 := by
    have e : ∀ x, wave A (-x) = wave A x := fun x => by simp [wave]
    simpa only [neg_zero,e,hv] using (integral_comp_neg_Ioi 0 (wave A)).symm
  have hj : IntegrableOn (wave A) (Iic 0) := by
    by_contra hc
    rw [integral_undef hc] at hn
    norm_num at hn
  constructor
  · simpa [Iic_union_Ioi] using hj.union hi
  · rw [← setIntegral_univ, ← Iic_union_Ioi (a:=(0:ℝ)),
      setIntegral_union (Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge (mem_Iic.mp hx) (mem_Ioi.mp hy)) measurableSet_Ioi hj hi,hn,hv]
    norm_num

theorem wave_stretch (hA : 0 < A) {k : ℕ} (hk : 0 < k) :
    Integrable (fun y : ℝ => wave A (y/(2*k))) ∧
    (∫ y : ℝ, wave A (y/(2*k))) = k/2 := by
  obtain ⟨hi,hv⟩ := wave_integral hA
  have hb : 0 < (2*(k:ℝ))⁻¹ := by positivity
  simp_rw [div_eq_inv_mul]
  constructor
  · exact (integrable_comp_mul_left_iff _ hb.ne').2 hi
  · rw [Measure.integral_comp_mul_left,hv,inv_inv,abs_of_pos (by positivity),smul_eq_mul]
    ring

#print axioms wave_integral
#print axioms wave_stretch
end Sharpness.Mellin.Mirror
