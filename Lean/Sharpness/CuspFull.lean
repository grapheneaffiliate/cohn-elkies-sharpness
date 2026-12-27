import Sharpness.CuspHeight
import Sharpness.CuspTailFinite
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open UpperHalfPlane ModularForm ModularGroup
open scoped Real MatrixGroups Manifold
namespace Sharpness.Cusp
variable {h : ℕ} (F : CuspForm 𝒮ℒ ((2*h:ℕ):ℤ))

theorem height_sq (τ : ℍ) :
    heightValue F τ ^ 2 = ‖petersson (↑(2*h:ℕ)) F F τ‖ := by
  simp [heightValue,petersson,Real.norm_of_nonneg τ.im_pos.le,
    sq]
  have hz : τ.im ^ ((2:ℤ)*↑h) = (τ.im ^ h)^2 := by
    rw [show (2:ℤ)*↑h = ↑(h*2:ℕ) by push_cast;ring,zpow_natCast,pow_mul]
  rw [hz]
  ring

theorem height_reduce (τ : ℍ) :
    ∃ z : ℍ, 3 ≤ 2*π*z.im ∧ heightValue F τ = heightValue F z := by
  obtain ⟨γ,hγ⟩ := exists_smul_mem_fd τ
  let z := γ • τ
  have hl : 1/2 ≤ z.im := by
    have hn : 3 ≤ 4 * z.im ^ 2 := three_le_four_mul_im_sq_of_mem_fd hγ
    nlinarith [z.im_pos]
  refine ⟨z,by nlinarith [Real.pi_gt_three],?_⟩
  have hg : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := MonoidHom.mem_range.mpr ⟨γ,rfl⟩
  have he : heightValue F z ^ 2 = heightValue F τ ^ 2 := by
    rw [height_sq,height_sq]
    exact SlashInvariantFormClass.norm_petersson_smul (f:=F) (f':=F) (τ:=τ) hg
  exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (pow_nonneg τ.im_pos.le _))
    (mul_nonneg (norm_nonneg _) (pow_nonneg z.im_pos.le _))).mp he.symm

theorem height_series (hh : 2 ≤ h) (τ : ℍ) (ht : 3 ≤ 2*π*τ.im) :
    heightValue F τ ≤ ∑' n, term h (qnorm F) (2*π*τ.im) n := by
  have hs := ModularForm.hasSum_qExpansion F one_pos one_mem_strictPeriods_SL τ
  have hq := hs.mul_right (↑(τ.im^h) : ℂ)
  have he : (fun n => ‖(qExpansion 1 F).coeff n *
      Function.Periodic.qParam 1 τ ^ n * (↑(τ.im^h) : ℂ)‖) =
      term h (qnorm F) (2*π*τ.im) := by
    funext n
    rw [norm_mul,norm_mul,norm_pow,Function.Periodic.norm_qParam,
      Complex.norm_real,Real.norm_of_nonneg (pow_nonneg τ.im_pos.le _),div_one,coe_im,
      ← Real.exp_natCast_mul,term,abs_of_nonneg (show 0 ≤ qnorm F n from norm_nonneg _),
      mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*π ≠ 0),qnorm,
      show (n:ℝ)*(-2*π*τ.im) = -↑n*(2*π*τ.im) by ring,mul_right_comm]
  have hu := (series_bound hh (height_nonneg F) (cusp_coeff F (by omega))
    (qnorm_zero F) ht).1
  rw [← he] at hu ⊢
  have hl := norm_tsum_le_tsum_norm hu
  rw [hq.tsum_eq,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg τ.im_pos.le _)] at hl
  exact hl
theorem cusp_approach (hh : 2 ≤ h) : Approach h (qnorm F) (heightSup F) := by
  intro ε hε
  obtain ⟨_,⟨τ,rfl⟩,hτ⟩ := (lt_csSup_iff (heights_bdd F) (Set.range_nonempty _)).mp
    (show heightSup F - ε < heightSup F by linarith)
  obtain ⟨z,hz,he⟩ := height_reduce F τ
  rw [he] at hτ
  exact ⟨_,hz,hτ.le.trans (height_series F hh z hz)⟩

theorem budget_to_all {a b m : ℕ} {P : ℕ → ℤ} (hh : 2 ≤ h) (ha : 0 < a) (hb : 0 < b)
    (match_coeff : ∀ n, (qExpansion 1 F).coeff n = (remainder h a b P n : ℂ))
    (test : 4 * budget h a b P < a * (h+1)^(h-1))
    (hm₀ : 0 < m) (hmh : m ≤ h) (low : ∀ j ∈ Finset.Icc m h, 0 < P j) :
    ∃ η : ℝ, 0 < η ∧ ∀ n ≥ m, η * (n:ℝ)^(2*h-1) ≤ P n := by
  have hg : ∀ j, qnorm F j = |remainder h a b P j| := by
    intro j
    rw [qnorm,match_coeff,Complex.norm_real,Real.norm_eq_abs]
  have hd : CoeffBound h (remainder h a b P) (heightSup F) := by
    intro n hn
    simpa only [hg,abs_abs] using cusp_coeff F (by omega) n hn
  have hy : Approach h (remainder h a b P) (heightSup F) := by
    simpa only [Approach,term,hg,abs_abs] using cusp_approach F hh
  exact exists_lower hh ha hb (height_nonneg F) hd hy test hm₀ hmh low

#print axioms height_sq
#print axioms height_reduce
#print axioms height_series
#print axioms cusp_approach
#print axioms budget_to_all
end Sharpness.Cusp
