import Sharpness.CEFiniteCriterion
import Sharpness.CELocalAverage
import Sharpness.CEFixedTest
import Sharpness.CEVolume

/-! A local sufficient test using physical-space values of Fourier competitors. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory Filter Metric
open scoped SchwartzMap
noncomputable section
namespace Sharpness.Packing
open HalfMass
variable {d : ℕ} {r R δ : ℝ} {f : 𝓢(Space d, ℂ)}

/-- Only the band from r to 2R is tested. -/
def GridTest (d : ℕ) (r : ℝ) : Prop :=
  ∀ T : ℝ, ∃ R : ℝ, T < R ∧
    ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (f : 𝓢(Space d, ℂ)), 0 < δ ∧ δ ≤ 1/20 ∧
      Feasible f r ∧ cost f < 1 + δ^2/5 ∧
      ∀ x : Space d, r ≤ ‖x‖ → ‖x‖ ≤ 2*R → ‖f x‖ ≤ δ*(f 0).re →
        ∃ m : ℕ, |‖x‖^2 - 2*m| ≤ ε

theorem local_count (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (he : density d r = 1)
    (hδ : 0 < δ) (hu : δ ≤ 1/20) (hf : Feasible f r) (hc : cost f < 1 + δ^2/5)
    (hR : 0 < R) :
    ∃ (z : Space d) (s : Finset (Space d)), Separated r (s : Set (Space d)) ∧
      (∀ x ∈ s, x ∈ ball z R) ∧ 4/5 * vol d R < s.card ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ‖f (x-y)‖ ≤ δ*(f 0).re := by
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (volume_padding d R hR (by norm_num : (0:ℝ)<4/5) (show (4:ℝ)/5 < (1-δ)^2 by nlinarith))
  obtain ⟨T,t,ht,hs,hb,hn,hsmall⟩ := fixed_test_windows hd hr hl he hδ hu hf hc (max 0 M)
  obtain ⟨_,htM⟩ := max_lt_iff.mp ht
  have hvol : 0 < vol d R := ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) hR).ne'
    measure_ball_lt_top.ne
  have hlt := (hM T htM.le).trans_le (mul_le_mul_of_nonneg_left
    (vol_mono d (le_add_of_nonneg_right hr.le)) (sq_nonneg _))
  have hcount : 4/5 * vol d R * vol d (T+R) < (t.card:ℝ) * vol d R := by
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (hlt.trans hn) hvol
  obtain ⟨z,s,hst,hbz,hcard⟩ := local_average_any hb hcount
  exact ⟨z,s,(fun _ hx _ hy hn => hs (hst hx) (hst hy) hn),hbz,hcard,
    fun x hx y hy hn => hsmall x (hst hx) y (hst hy) hn⟩

theorem test_patches (hd : 0 < d) (hr : 0 < r) (hl : LP d r = 1) (he : density d r = 1)
    (h : GridTest d r) : Patches d r := by
  intro T
  obtain ⟨M,hM⟩ := eventually_atTop.1 (patch_padding d hr)
  obtain ⟨R,hR,H⟩ := h (max T (max 0 M))
  obtain ⟨hT,hR'⟩ := max_lt_iff.mp hR
  obtain ⟨hpos,hRM⟩ := max_lt_iff.mp hR'
  let c := 4/5 * vol d R
  have hc : 0 ≤ c := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  refine ⟨R,hT,⌊c⌋₊ + 1,(hM R hRM.le).trans ?_,?_⟩
  · simpa using Nat.lt_floor_add_one c
  intro ε hε
  obtain ⟨δ,f,hδ,hu,hf,hcost,hgrid⟩ := H ε hε
  obtain ⟨z,s,hs,hb,hn,hsmall⟩ := local_count hd hr hl he hδ hu hf hcost hpos
  have hle : ⌊c⌋₊ + 1 ≤ s.card := (Nat.floor_lt hc).mpr hn
  let p := fun i : Fin (⌊c⌋₊+1) => s.equivFin.symm (Fin.castLE hle i)
  refine ⟨fun i => (p i).val - z, ?_, ?_⟩
  · intro i
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact (mem_ball.mp (hb _ (p i).property)).le
  intro i j hij
  have hn' : (p i).val ≠ (p j).val := by
    intro heq
    have he' := s.equivFin.symm.injective (Subtype.ext heq : p i = p j)
    exact hij (Fin.ext (congrArg (fun k : Fin s.card => k.val) he'))
  have hlow : r ≤ dist (p i).val (p j).val := hs (p i).property (p j).property hn'
  have hhi : dist (p i).val (p j).val ≤ 2*R := by
    linarith [dist_triangle_right (p i).val (p j).val z,
      mem_ball.mp (hb _ (p i).property),mem_ball.mp (hb _ (p j).property)]
  rw [dist_sub_right]
  refine ⟨hlow.trans (le_add_of_nonneg_right hε.le),?_⟩
  rw [dist_eq_norm] at hlow hhi ⊢
  exact hgrid _ hlow hhi (hsmall _ (p i).property _ (p j).property hn')

#print axioms local_count
#print axioms test_patches

end Sharpness.Packing
