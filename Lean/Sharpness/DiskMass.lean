import Sharpness.RealRates
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Growth of Jensen sums

Mass already in the smaller disk contributes exactly log(t/r) per
unit of multiplicity. New mass in the annulus contributes a
nonnegative amount. No zero at the common center is allowed.
-/

set_option autoImplicit false
open Function Real

namespace Sharpness

variable {ι : Type*} {d : ι → ℝ} {n : ℝ → ι → ℝ}

/-- The hypotheses isolate the finite divisor data used from complex analysis. -/
structure DiskMass (d : ι → ℝ) (n : ℝ → ι → ℝ) : Prop where
  finite : ∀ r, HasFiniteSupport (n r)
  nonneg : ∀ r i, 0 ≤ n r i
  near : ∀ r i, 0 < r → n r i ≠ 0 → 0 < d i ∧ d i ≤ r
  nested : ∀ r t i, 0 < r → r ≤ t → n r i ≠ 0 → n r i = n t i

noncomputable def jSum (d : ι → ℝ) (n : ℝ → ι → ℝ) (r : ℝ) :=
  ∑ᶠ i, n r i * Real.log (r * (d i)⁻¹)

theorem one_term_nonneg (h : DiskMass d n) {r : ℝ} (hr : 0 < r) (i : ι) :
    0 ≤ n r i * Real.log (r * (d i)⁻¹) := by
  rcases eq_or_ne (n r i) 0 with h0 | hn
  · simp [h0]
  obtain ⟨hi, hle⟩ := h.near _ _ hr hn
  rw [← div_eq_mul_inv]
  exact mul_nonneg (h.nonneg _ _) (Real.log_nonneg ((one_le_div hi).mpr hle))

theorem jSum_nonneg (h : DiskMass d n) {r : ℝ} (hr : 0 < r) :
    0 ≤ jSum d n r :=
  finsum_nonneg (one_term_nonneg h hr)

theorem jSum_increment (h : DiskMass d n) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    jSum d n r + (∑ᶠ i, n r i) * Real.log (t / r) ≤ jSum d n t := by
  have ht := hr.trans_le hrt
  have hs (p : ℝ) (f : ι → ℝ) : HasFiniteSupport (fun i => n p i * f i) := by
    refine (h.finite p).subset ?_
    intro i hi
    simp only [mem_support, ne_eq] at hi ⊢
    exact left_ne_zero_of_mul hi
  unfold jSum
  rw [finsum_mul, ← finsum_add_distrib (hs r (fun i => Real.log (r * (d i)⁻¹)))
    (hs r (fun _ => Real.log (t / r)))]
  refine finsum_le_finsum ?_ (hs t (fun i => Real.log (t * (d i)⁻¹))) ?_
  · refine (h.finite r).subset ?_
    intro i hi
    simp only [mem_support, ne_eq] at hi ⊢
    intro hz
    apply hi
    simp [hz]
  intro i
  rcases eq_or_ne (n r i) 0 with h0 | hn
  · simp only [h0, zero_mul, add_zero]
    exact one_term_nonneg h ht i
  obtain ⟨hi, _⟩ := h.near _ _ hr hn
  dsimp only
  rw [h.nested r t i hr hrt hn, ← mul_add, ← div_eq_mul_inv, ← div_eq_mul_inv,
      Real.log_div hr.ne' hi.ne', Real.log_div ht.ne' hr.ne', Real.log_div ht.ne' hi.ne']
  exact le_of_eq (by ring)

theorem jSum_lower (h : DiskMass d n) {a b L R : ℝ} (hL : 0 < L) (hb : 0 < b)
    (hba : b < a) (hLR : L ≤ R)
    (count : ∀ r, L ≤ r → r ≤ R → 2 * a * r ≤ ∑ᶠ i, n r i) :
    2 * b * (R - L) ≤ jSum d n R := by
  refine le_trans (le_add_of_nonneg_left (jSum_nonneg h hL)) ?_
  refine log_steps hL hb hba hLR ?_
  intro r t hLr hrt htR
  have hr := hL.trans_le hLr
  apply le_trans _ (jSum_increment h hr hrt)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (count _ hLr (hrt.trans htR))
    (Real.log_nonneg ((one_le_div hr).mpr hrt))) _

end Sharpness

#print axioms Sharpness.jSum_nonneg
#print axioms Sharpness.jSum_increment
#print axioms Sharpness.jSum_lower
