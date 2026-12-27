import Sharpness.SeriesRows
import Sharpness.TailExample

/-!
# A dimension-eight witness for all four series rows

The two profiles coincide at each sampled squared radius. The only
nontrivial sum is the second, where the two surviving terms cancel
using the first E₄ coefficient and the actual derivative of F at two.
This example tests the endpoint assumptions, including the dilation
identity. It does not assert that the profiles form a Fourier pair.
-/

set_option autoImplicit false

namespace Sharpness.Dilation.Example
open JetRank

private theorem same_values : values F = values H := by
  funext i
  cases i with
  | zero => simp [values, F0, H0]
  | succ i =>
    obtain ⟨hf, hh, _⟩ := mesh (i+1) (by omega)
    simp only [values, hf, hh]

private theorem at_one : JetRank.slopes F H 1 = -1/120 := by
  norm_num [JetRank.slopes, values, slopes.1.deriv, slopes.2.deriv]

private theorem two_terms {f : ℕ → ℂ} (hz : ∀ i : ℕ, 1 < i → f i = 0)
    (h : f 0 + f 1 = 0) : HasSum f 0 := by
  have hs : HasSum f (∑ i ∈ ({0,1} : Finset ℕ), f i) :=
    hasSum_sum_of_ne_finset_zero (by
      intro i hi
      simp at hi
      exact hz i (by omega))
  rwa [Finset.sum_pair (by decide : (0:ℕ) ≠ 1), h] at hs

theorem series : SeriesRows 4 (values F) (values H) (JetRank.slopes F H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b c _
    simp only [same_values, sub_self, Pi.zero_apply, mul_zero]
    exact hasSum_zero
  · intro b c hw
    obtain ⟨rfl, rfl⟩ : b = 1 ∧ c = 0 := by omega
    apply two_terms
    · intro i hi
      obtain ⟨_, hh, dh, df⟩ := mesh i hi.le
      simp [JetRank.slopes, values, timesIndex, hh, dh.deriv, (df hi).deriv]
    · have q0 : (mono 0 1 0 0).1 = 1 := by decide +kernel
      have q1 : (mono 0 1 0 1).1 = 240 := by decide +kernel
      have hzero : values H 1 = 0 := by
        simpa only [values, Complex.ofReal_eq_zero] using (mesh 1 le_rfl).2.1
      have horigin : values H 0 = 1 := by simp [values, H0]
      norm_num [qcoef, q0, q1, timesIndex, at_one, hzero, horigin]
  · intro b c a d hb ha
    obtain ⟨rfl, rfl⟩ : a = b ∧ d = c := by omega
    simp only [sub_self, zero_mul]
    exact hasSum_zero
  · intro b c hw
    omega

theorem endpoint : Sharpness.JetRank.Endpoint 8 (6/5) A F H := by
  refine ⟨witness, ?_, ?_, series⟩
  · intro i hi
    exact ((mesh i hi.le).2.2.2 hi).differentiableAt
  · intro i hi
    exact (mesh i hi).2.2.1.differentiableAt

#print axioms series
#print axioms endpoint

end Sharpness.Dilation.Example
