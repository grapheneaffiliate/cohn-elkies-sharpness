import Sharpness.DilationTail
import Sharpness.JetRows
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A concrete witness to the scalar dilation hypotheses

Here A is the actual Eisenstein series of weight four. On the open
scale interval (1,6/5), precisely two terms contribute. The profiles
verify the scalar assumptions only. No Fourier relation is asserted.
-/

set_option autoImplicit false

namespace Sharpness.Dilation.Example
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def A (n : ℕ) : ℝ := JetRank.e4 n

def H (x : ℝ) : ℝ := max 0 (1-x)

def F (x : ℝ) : ℝ :=
  15/16 * H x + min 1 (max 0 (7-2*x)) * (((2 / max 1 x)^4 - 1)/240)

theorem positive (n : ℕ) : 0 < A n := by
  unfold A
  apply Int.cast_pos.mpr
  cases n with
  | zero => decide +kernel
  | succ n =>
    unfold JetRank.e4
    rw [JetRank.eisenstein, List.range_succ, List.map_append, List.sum_append]
    apply mul_pos (by norm_num)
    apply add_pos_of_nonneg_of_pos
    · apply List.sum_nonneg
      intro x hx
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
      split <;> positivity
    · simp only [List.map_singleton, List.sum_singleton, Nat.succ_pos, Nat.mod_self,
        and_self, ite_true]
      positivity

theorem A0 : A 0 = 1 := by
  have h : JetRank.e4 0 = 1 := by decide +kernel
  simp [A, h]

theorem A1 : A 1 = 240 := by
  have h : JetRank.e4 1 = 240 := by decide +kernel
  norm_num [A, h]

theorem H0 : H 0 = 1 := by norm_num [H]
theorem F0 : F 0 = 1 := by norm_num [F, H0]

theorem flat {x : ℝ} (hx : 1 ≤ x) : H x = 0 := max_eq_left (by linarith)

theorem middle {x : ℝ} (hx : 1 ≤ x) (hy : x ≤ 3) :
    F x = ((2/x)^4 - 1)/240 := by
  unfold F
  rw [flat hx, max_eq_right hx, min_eq_left
    ((show 1 ≤ 7 - 2*x by linarith).trans (le_max_right _ _))]
  ring

theorem outside {x : ℝ} (hx : 7/2 ≤ x) : F x = 0 := by
  unfold F
  rw [flat (by linarith : 1 ≤ x), max_eq_left (by linarith : 7 - 2*x ≤ 0)]
  norm_num

theorem negative (x : ℝ) (hx : 2 ≤ x) : F x ≤ 0 := by
  have hx' : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  unfold F
  rw [flat hx', mul_zero, zero_add, max_eq_right hx']
  apply mul_nonpos_of_nonneg_of_nonpos (le_min (by norm_num) (le_max_left _ _))
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_one₀ (by positivity) ((div_le_one hp).mpr hx))) (by norm_num)

theorem sum_identity (u : ℝ) (hu : u ∈ Ioo (1:ℝ) (6/5)) :
    HasSum (term 8 A F H u) 0 := by
  obtain ⟨hu, hv⟩ := hu
  have hp : 0 < u := by linarith
  have hu2 : 1 ≤ u^2 := one_le_pow₀ hu.le
  have hv2 : u^2 ≤ 3/2 := by nlinarith
  have hflat (n : ℕ) (hn : 1 ≤ n) : H ((2*n)/u^2) = 0 := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact flat ((le_div_iff₀ (by positivity : 0 < u^2)).mpr (by linarith))
  have ht : ∀ i ∉ ({0,1} : Finset ℕ), term 8 A F H u i = 0 := by
    intro n hn
    simp at hn
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have hm : 7/2 ≤ u^2 * (2*n) :=
      (show 7/2 ≤ 2*(n:ℝ) by linarith).trans (le_mul_of_one_le_left (by positivity) hu2)
    unfold term
    rw [hflat n (by omega), outside hm]
    ring
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) ht
  have hsum : (∑ i ∈ ({0,1} : Finset ℕ), term 8 A F H u i) = 0 := by
    rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 1)]
    unfold term
    rw [hflat 1 le_rfl, A0, A1]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, one_mul, mul_one, zero_div,
      H0, F0, sub_zero]
    rw [middle (by linarith : 1 ≤ u^2*2) (by linarith)]
    field_simp
    ring
  rwa [hsum] at hs

theorem witness : Data 8 1 (6/5) A F H := by
  have hc : Continuous H := continuous_const.max (continuous_const.sub continuous_id')
  have hx : Continuous (fun x : ℝ => max 1 x) := continuous_const.max continuous_id'
  have hq := (continuous_const (y := (2:ℝ))).div hx
    (fun x => (lt_of_lt_of_le zero_lt_one (le_max_left 1 x)).ne')
  have hw : Continuous (fun x : ℝ => min 1 (max 0 (7-2*x))) :=
    continuous_const.min (continuous_const.max
      (continuous_const.sub (continuous_const.mul continuous_id')))
  refine ⟨by decide, by norm_num, A0, by intro n hn hn'; omega, fun n _ => positive n,
    F0, H0, ?_, fun x _ => le_max_left _ _, ?_, hc.continuousOn, ?_⟩
  · intro x hx'
    exact negative x (by simpa using hx')
  · exact ((continuous_const.mul hc).add
      (hw.mul (((hq.pow 4).sub continuous_const).div_const _))).continuousOn
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact sum_identity u hu

theorem slopes : HasDerivAt F (-1/120) 2 ∧ HasDerivAt H 0 2 := by
  constructor
  · have h := (((((hasDerivAt_id' (2:ℝ)).inv (by norm_num)).const_mul 2).pow 4).sub_const 1).div_const 240
    norm_num at h
    rw [neg_div]
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (by norm_num : (1:ℝ) < 2),
        eventually_lt_nhds (by norm_num : (2:ℝ) < 3)] with x hx hy
    simpa [div_eq_mul_inv] using middle hx.le hy.le
  · apply (hasDerivAt_const (2:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (by norm_num : (1:ℝ) < 2)] with x hx
    exact flat hx.le

/-- Apply the general endpoint argument to this concrete sequence. -/
theorem mesh (n : ℕ) (hn : 1 ≤ n) :
    F (2*n) = 0 ∧ H (2*n) = 0 ∧ HasDerivAt H 0 (2*n) ∧
      (1 < n → HasDerivAt F 0 (2*n)) := by
  obtain ⟨hF, hH⟩ := witness.zeros hn
  refine ⟨hF, hH, witness.clamped hn ?_ ?_⟩
  · have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
    have he : HasDerivAt H 0 (2*n) := by
      apply (hasDerivAt_const (2*(n:ℝ)) (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds (by linarith : 1 < 2*(n:ℝ))] with x h
      exact flat h.le
    exact he.differentiableAt
  · intro h
    have hx : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    have he : HasDerivAt F 0 (2*n) := by
      apply (hasDerivAt_const (2*(n:ℝ)) (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds (by linarith : 7/2 < 2*(n:ℝ))] with x h'
      exact outside h'.le
    exact he.differentiableAt

#print axioms mesh
#print axioms positive
#print axioms sum_identity
#print axioms witness
#print axioms slopes

end
end Sharpness.Dilation.Example
