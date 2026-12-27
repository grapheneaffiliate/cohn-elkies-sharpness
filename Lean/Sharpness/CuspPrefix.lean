import Sharpness.CuspPositive

/-! A finite integer prefix suffices. No integrality hypothesis beyond
the checked index is used in the analytic part. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups
noncomputable section
namespace Sharpness.Cusp

variable {a b h m : ℕ} {P : ℕ → ℤ}
variable (G : ModularForm 𝒮ℒ ((2*h:ℕ):ℤ))

theorem prefix_positive (hh : 2 ≤ h) (ha : 0 < a) (hb : 0 < b)
    {p : ℕ → ℝ} (hp : ∀ j, (qExpansion 1 G).coeff j = (p j:ℂ))
    (link : ∀ j ≤ h, p j = (P j:ℝ)) (hp₀ : P 0 = 1)
    (he : -(2 * (↑(2*h:ℕ) : ℂ) / bernoulli (2*h)) = (a:ℂ) / b)
    (test : 4 * budget h a b P < a * (h+1)^(h-1))
    {delta : ℝ} (hdelta : delta ≤ (a:ℝ) / b / 2)
    (low : ∀ j ∈ Finset.Icc m h, delta * (j:ℝ)^(2*h-1) ≤ P j) :
    ∀ j ≥ m, delta * (j:ℝ)^(2*h-1) ≤ p j := by
  have hk : 3 ≤ 2*h := by omega
  have hev : Even (2*h) := ⟨h, by omega⟩
  let g := G - E hk
  let r (n : ℕ) : ℝ := if n = 0 then 0 else p n - (a:ℝ)/b * divisorSum h n
  have hg (n : ℕ) : (qExpansion 1 g).coeff n = (r n : ℂ) := by
    change (qExpansion 1 (⇑G - ⇑(E hk))).coeff n = _
    rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub, hp,
      E_qExpansion_coeff hk hev, he]
    by_cases hn : n = 0
    · simp [hn,r,link 0 (Nat.zero_le _),hp₀]
    · unfold r
      rw [ite_eq_right hn,ite_eq_right hn,ArithmeticFunction.sigma_apply]
      unfold divisorSum
      push_cast
      rfl
  let F := g.toCuspForm (by simp [hg,r])
  have hF : ∀ j, qnorm F j = |r j| := by
    intro j
    change ‖(qExpansion 1 g).coeff j‖ = _
    rw [hg,Complex.norm_real,Real.norm_eq_abs]
  have hd : CoeffBound h r (heightSup F) := by
    intro n hn
    simpa only [hF,abs_abs] using cusp_coeff F (by omega) n hn
  have hy : Approach h r (heightSup F) := by
    simpa only [Approach,term,hF,abs_abs] using cusp_approach F hh
  have hsum : firstSum h r = firstSum h (remainder h a b P) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [r,link j (Finset.mem_Icc.mp hj).2,remainder]
  have ht := finite_check hb test
  rw [← hsum] at ht
  intro j hj
  by_cases hu : j ≤ h
  · rw [link j hu]
    exact low _ (Finset.mem_Icc.mpr ⟨hj,hu⟩)
  have hpos : 0 < j := by omega
  have hσ : (j:ℝ)^(2*h-1) ≤ divisorSum h j := by exact_mod_cast divisor_lower h hpos
  have hc : 0 < (a:ℝ)/b := by positivity
  refine (mul_le_mul_of_nonneg_right hdelta (by positivity : 0 ≤ (j:ℝ)^(2*h-1))).trans ?_
  refine tail_of_approach (P:=p) hh (height_nonneg F) hd (by simp [r]) hy hc ht
    (lt_of_not_ge hu) ?_
  simp only [r,ite_eq_right hpos.ne']
  linarith only [mul_le_mul_of_nonneg_left hσ hc.le]

#print axioms prefix_positive
end Sharpness.Cusp
