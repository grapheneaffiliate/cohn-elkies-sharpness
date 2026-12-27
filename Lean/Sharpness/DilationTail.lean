import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vanishing at the dilation endpoint

The positive summation identity is used on a right interval at almost
every dilation, without imposing an identity or summability at one.
The two zeros at each tail index follow from continuity of two individual
terms. At an interior extremum, a supplied derivative must vanish.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology

namespace Sharpness.Dilation
noncomputable section

/-- The nth summand of B_A in the squared-radius variable. -/
def term (d : ℕ) (A : ℕ → ℝ) (F H : ℝ → ℝ) (u : ℝ) (n : ℕ) : ℝ :=
  A n * (F (u^2 * (2*n)) - (u^d)⁻¹ * H ((2*n)/u^2))

structure Data (d l : ℕ) (b : ℝ) (A : ℕ → ℝ) (F H : ℝ → ℝ) : Prop where
  hpos : 0 < l
  hb : 1 < b
  a0 : A 0 = 1
  az : ∀ n : ℕ, 0 < n → n < l → A n = 0
  apos : ∀ n : ℕ, l ≤ n → 0 < A n
  f0 : F 0 = 1
  h0 : H 0 = 1
  fsign : ∀ x : ℝ, 2*l ≤ x → F x ≤ 0
  hsign : ∀ x : ℝ, 0 ≤ x → 0 ≤ H x
  fcont : ContinuousOn F (Ioi 0)
  hcont : ContinuousOn H (Ioi 0)
  hsum : ∀ᵐ u ∂volume.restrict (Ioo 1 b), HasSum (term d A F H u) 0

variable {d l n : ℕ} {b u : ℝ} {A : ℕ → ℝ} {F H : ℝ → ℝ}

private theorem endpoint {f : ℝ → ℝ} (hb : 1 < b) (hc : ContinuousAt f 1)
    (h : ∀ᵐ u ∂volume.restrict (Ioo 1 b), 1 < u → 0 ≤ f u) : 0 ≤ f 1 := by
  by_contra! hneg
  have he : ∀ᶠ u in 𝓝 (1 : ℝ), f u < 0 :=
    hc.eventually_lt continuousAt_const hneg
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds he)
  have hp : volume (Ioo 1 (min b r)) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min hb hr))).ne'
  obtain ⟨v, hv, hv'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl (min_le_left _ _)) h)
  have hvn : f v < 0 := hsub ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩
  exact hvn.not_ge (hv' hv.1)

theorem Data.term_nonpos (h : Data d l b A F H) (hu : 1 ≤ u) (hn : 0 < n) :
    term d A F H u n ≤ 0 := by
  unfold term
  by_cases hnl : n < l
  · rw [h.az n hn hnl, zero_mul]
  have hm : (l : ℝ) ≤ n := by exact_mod_cast le_of_not_gt hnl
  have hu' : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hxn : 2*(l:ℝ) ≤ u^2 * (2*n) :=
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu))
  apply mul_nonpos_of_nonneg_of_nonpos (h.apos n (le_of_not_gt hnl)).le
  exact sub_nonpos.mpr ((h.fsign _ hxn).trans
    (mul_nonneg (by positivity) (h.hsign _ (by positivity))))

theorem Data.two_terms (h : Data d l b A F H) (hu : 1 < u)
    (hs : HasSum (term d A F H u) 0) (hn : 0 < n) :
    0 ≤ 1 - (u^d)⁻¹ + term d A F H u n := by
  have hle := sum_le_hasSum ({0,n} : Finset ℕ) (by
    intro i hi
    exact neg_nonneg.mpr (h.term_nonpos hu.le (Nat.pos_of_ne_zero (by
      rintro rfl
      simp at hi)))) hs.neg
  rw [Finset.sum_pair hn.ne, ← neg_add, neg_zero, neg_nonpos] at hle
  have hz : term d A F H u 0 = 1 - (u^d)⁻¹ := by
    simp [term, h.a0, h.f0, h.h0]
  rwa [hz] at hle

theorem Data.zeros (h : Data d l b A F H) (hn : l ≤ n) :
    F (2*n) = 0 ∧ H (2*n) = 0 := by
  have hn' := h.hpos.trans_le hn
  have hp : 0 < 2*(n:ℝ) := by positivity
  have hc : ContinuousAt (fun u => 1 - (u^d)⁻¹ + term d A F H u n) (1:ℝ) := by
    have hf : ContinuousAt (fun u : ℝ => F (u^2 * (2*n))) 1 := by
      have hcf : ContinuousAt F ((1:ℝ)^2 * (2*n)) := h.fcont.continuousAt
        (Ioi_mem_nhds (by simpa using hp))
      have harg := ((continuousAt_id' (1:ℝ)).pow 2).mul_const (2*(n:ℝ))
      exact ContinuousAt.comp hcf harg
    have hh : ContinuousAt (fun u : ℝ => H ((2*n)/u^2)) 1 := by
      have hch : ContinuousAt H ((2*n)/(1:ℝ)^2) := h.hcont.continuousAt
        (Ioi_mem_nhds (by simpa using hp))
      have harg := (continuousAt_const (x := (1:ℝ)) (y := 2*(n:ℝ))).div
        ((continuousAt_id' (1:ℝ)).pow 2) (by norm_num)
      exact ContinuousAt.comp hch harg
    have hi : ContinuousAt (fun u : ℝ => (u^d)⁻¹) 1 :=
      ((continuousAt_id' (1:ℝ)).pow d).inv₀ (by simp)
    unfold term
    exact ((continuousAt_const (y := (1 : ℝ))).sub hi).add
      ((continuousAt_const (y := A n)).mul (hf.sub (hi.mul hh)))
  have hle := endpoint h.hb hc (h.hsum.mono fun u hs hu => h.two_terms hu hs hn')
  simp only [term, one_pow, inv_one, sub_self, one_mul, div_one, zero_add] at hle
  have hdiff := nonneg_of_mul_nonneg_right hle (h.apos n hn)
  have hF := h.fsign (2*n) (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by norm_num))
  have hH := h.hsign _ hp.le
  constructor <;> linarith

theorem Data.clamped (h : Data d l b A F H) (hn : l ≤ n)
    (hH : DifferentiableAt ℝ H (2*n))
    (hF : l < n → DifferentiableAt ℝ F (2*n)) :
    HasDerivAt H 0 (2*n) ∧ (l < n → HasDerivAt F 0 (2*n)) := by
  obtain ⟨hf, hh⟩ := h.zeros hn
  have hn' := h.hpos.trans_le hn
  have hm : IsLocalMin H (2*n) := by
    filter_upwards [eventually_gt_nhds (by positivity : 0 < 2*(n:ℝ))] with x hx
    exact hh.trans_le (h.hsign x hx.le)
  constructor
  · rw [← hm.deriv_eq_zero]
    exact hH.hasDerivAt
  · intro hnl
    have hgt : 2*(l:ℝ) < 2*(n:ℝ) :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hnl) (by norm_num)
    have hM : IsLocalMax F (2*n) := by
      filter_upwards [eventually_gt_nhds hgt] with x hx
      exact (h.fsign x hx.le).trans_eq hf.symm
    rw [← hM.deriv_eq_zero]
    exact (hF hnl).hasDerivAt

#print axioms Data.clamped
#print axioms Data.term_nonpos
#print axioms Data.two_terms
#print axioms Data.zeros

end
end Sharpness.Dilation
