import Sharpness.CuspFull
import Sharpness.ThetaBound
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule

/-! Deduct the Eisenstein term before applying the integer test. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups
noncomputable section
namespace Sharpness.Cusp

variable {a b h m : ℕ} {P : ℕ → ℤ}
variable (G : ModularForm 𝒮ℒ ((2*h:ℕ):ℤ))

theorem cusp_remainder (hh : 2 ≤ h) (hp : ∀ n : ℕ, (qExpansion 1 G).coeff n = (P n : ℂ))
    (hp₀ : P 0 = 1)
    (hb : -(2 * (↑(2*h:ℕ) : ℂ) / bernoulli (2*h)) = (a:ℂ) / b) :
    ∃ F : CuspForm 𝒮ℒ ((2*h:ℕ):ℤ),
      ∀ n : ℕ, (qExpansion 1 F).coeff n = (remainder h a b P n : ℂ) := by
  have hk : 3 ≤ 2*h := by omega
  have he : Even (2*h) := ⟨h, by omega⟩
  let g := G - E hk
  have hg (n : ℕ) : (qExpansion 1 g).coeff n = (remainder h a b P n : ℂ) := by
    change (qExpansion 1 (⇑G - ⇑(E hk))).coeff n = _
    rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub, hp,
      E_qExpansion_coeff hk he, hb, remainder]
    by_cases hn : n = 0
    · simp [hn,hp₀]
    · rw [ite_eq_right hn,ite_eq_right hn,ArithmeticFunction.sigma_apply]
      unfold divisorSum
      push_cast
      rfl
  have hz : (qExpansion 1 g).coeff 0 = 0 := by simp [hg,remainder]
  exact ⟨g.toCuspForm hz,hg⟩

theorem positive_all (hh : 2 ≤ h) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ n : ℕ, (qExpansion 1 G).coeff n = (P n : ℂ)) (hp₀ : P 0 = 1)
    (he : -(2 * (↑(2*h:ℕ) : ℂ) / bernoulli (2*h)) = (a:ℂ) / b)
    (test : 4 * budget h a b P < a * (h+1)^(h-1))
    {delta : ℝ} (hdelta : delta ≤ (a:ℝ) / b / 2)
    (low : ∀ j ∈ Finset.Icc m h, delta * (j:ℝ)^(2*h-1) ≤ P j) :
    ∀ j ≥ m, delta * (j:ℝ)^(2*h-1) ≤ P j := by
  obtain ⟨F,hF⟩ := cusp_remainder G hh hp hp₀ he
  have hg : ∀ j, qnorm F j = |remainder h a b P j| := by
    intro j
    rw [qnorm,hF,Complex.norm_real,Real.norm_eq_abs]
  have hd : CoeffBound h (remainder h a b P) (heightSup F) := by
    intro n hn
    simpa only [hg,abs_abs] using cusp_coeff F (by omega) n hn
  have hy : Approach h (remainder h a b P) (heightSup F) := by
    simpa only [Approach,term,hg,abs_abs] using cusp_approach F hh
  exact fun j hj => lower_of_budget hh ha hb (height_nonneg F) hd hy test hdelta low hj

#print axioms cusp_remainder
#print axioms positive_all
end Sharpness.Cusp
