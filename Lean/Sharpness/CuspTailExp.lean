import Sharpness.CuspTail

/-!
# Exponential majorant for the modular tail

Writing y for 2π times the imaginary part gives the normalized summand
|g n| (y / (2π))^h exp(-n y). The argument needs y ≥ 3 only.
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Sharpness.Cusp
open Finset
open scoped Real
variable {h n : ℕ} {y M c : ℝ} {g P : ℕ → ℝ}

private theorem exp_quadratic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x^2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  norm_num [sum_range_succ,Nat.factorial] at h
  exact h

private theorem exp_fit {x : ℝ} (hx : 3 ≤ x) :
    x * Real.exp (1 - x) ≤ Real.exp (-x/4) := by
  have hl : x ≤ Real.exp (3*x/4-1) := by
    apply le_trans _ (exp_quadratic (show 0 ≤ 3*x/4-1 by linarith))
    linarith only [hx,sq_nonneg (x-3)]
  refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem exponential_tail (hh : 0 < h) (hn : h < n) {x : ℝ}
    (hx : 3*(n:ℝ)/h ≤ x) :
    (x * Real.exp (1-x))^h ≤ (1/2:ℝ)^n := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hnh : (h:ℝ) ≤ n := by exact_mod_cast hn.le
  have hprod := (div_le_iff₀ hp).mp hx
  have h3 : 3 ≤ x := le_of_mul_le_mul_right (by linarith only [hprod,hnh]) hp
  have hhalf : Real.exp (-(3/4)) ≤ (1/2:ℝ) := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num) (exp_quadratic (show (0:ℝ) ≤ 3/4 by norm_num))
  calc
    _ ≤ (Real.exp (-x/4))^h :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_pos _).le) (exp_fit h3) h
    _ ≤ (Real.exp (-(3/4)))^n := by
      rw [← Real.exp_natCast_mul,← Real.exp_natCast_mul,Real.exp_le_exp]
      linarith only [hprod]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hhalf _

def term (h : ℕ) (g : ℕ → ℝ) (y : ℝ) (n : ℕ) : ℝ :=
  |g n| * (y / (2*π))^h * Real.exp (-(n:ℝ)*y)

theorem term_at_optimal (hn : 0 < n) :
    term h g ((h:ℝ)/n) n = |g n| * ((h:ℝ)/(2*π*Real.exp 1*n))^h := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : Real.exp (-(n:ℝ)*((h:ℝ)/n)) = ((Real.exp 1)⁻¹)^h := by
    rw [← Real.exp_neg,← Real.exp_natCast_mul]
    congr 1
    field_simp
  rw [term,he,mul_assoc,← mul_pow]
  congr 2
  field_simp

theorem coeff_of_term_bound (hh : 0 < h)
    (bound : ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → term h g y n ≤ M) :
    CoeffBound h g M := by
  intro n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have ht := bound n hn _ (by positivity : 0 < (h:ℝ)/n)
  rw [term_at_optimal hn,← inv_div,inv_pow,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at ht
  exact ht

private theorem term_prefix (hh : 0 < h) (hy : 3 ≤ y) (hn : 0 < n) :
    term h g y n ≤ |g n| * ((h:ℝ)/(2*π*Real.exp 1*n))^h := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hy' : 0 ≤ y := by linarith
  let x := (n:ℝ)*y/h
  have hxy : x ≤ Real.exp (x-1) := by simpa using Real.add_one_le_exp (x-1)
  have hbase : (y/(2*π)) * Real.exp (-x) ≤ (h:ℝ)/(2*π*Real.exp 1*n) := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hxy
    unfold x at *
    field_simp at hxy ⊢
    linarith only [hxy]
  have he : Real.exp (-(n:ℝ)*y) = (Real.exp (-x))^h := by
    rw [← Real.exp_natCast_mul]
    unfold x
    congr 1
    field_simp
  rw [term,he,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (abs_nonneg _)

theorem term_tail (hh : 0 < h) (hm : 0 ≤ M) (hg : CoeffBound h g M)
    (hy : 3 ≤ y) (hn : h < n) : term h g y n ≤ M * (1/2:ℝ)^n := by
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hy' : 0 ≤ y := by linarith
  let x := (n:ℝ)*y/h
  have hx : 3*(n:ℝ)/h ≤ x := by
    apply div_le_div_of_nonneg_right _ hp.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)
  have he : Real.exp (-(n:ℝ)*y) = (Real.exp (-x))^h := by
    rw [← Real.exp_natCast_mul]
    unfold x
    congr 1
    field_simp
  have hex : (2*π*Real.exp 1*(n:ℝ)/h) * (y/(2*π)) * Real.exp (-x) =
      x * Real.exp (1-x) := by
    rw [sub_eq_add_neg,Real.exp_add]
    unfold x
    field_simp
  rw [term,he]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hg n (by omega)) (by positivity :
      0 ≤ (y/(2*π))^h)) (by positivity : 0 ≤ Real.exp (-x)^h)).trans ?_
  rw [mul_assoc M,← mul_pow,mul_assoc M,← mul_pow,hex]
  exact mul_le_mul_of_nonneg_left (exponential_tail hh hn hx) hm

theorem series_bound (hh : 2 ≤ h) (hm : 0 ≤ M) (hg : CoeffBound h g M) (hz : g 0 = 0)
    (hy : 3 ≤ y) : Summable (term h g y) ∧
    (∑' n, term h g y n) ≤ (∑ j ∈ Icc 1 h,
      |g j| * ((h:ℝ)/(2*π*Real.exp 1*j))^h) + M/2 := by
  have hh' : 0 < h := by omega
  have hy' : 0 ≤ y := by linarith
  have ht (j : ℕ) : term h g y (j+(h+1)) ≤ M * (1/2:ℝ)^(h+1) * (1/2:ℝ)^j := by
    rw [mul_assoc,← pow_add,add_comm (h+1)]
    exact term_tail hh' hm hg hy (by omega)
  have hgeo := (hasSum_geometric_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_left (M * (1/2:ℝ)^(h+1))
  have ht' : Summable (fun j : ℕ => term h g y (j+(h+1))) :=
    Summable.of_nonneg_of_le (fun j => by unfold term; positivity) ht hgeo.summable
  have hs : Summable (term h g y) := (summable_nat_add_iff (h+1)).mp ht'
  refine ⟨hs,?_⟩
  rw [← hs.sum_add_tsum_nat_add (h+1),← sum_range_add_sum_Ico _ (by omega : 1 ≤ h+1),
    Ico_add_one_right_eq_Icc,range_one,sum_singleton,show term h g y 0 = 0 by simp [term,hz],
    zero_add]
  apply add_le_add
  · exact sum_le_sum fun j hj => term_prefix hh' hy (mem_Icc.mp hj).1
  · refine (ht'.tsum_le_tsum ht hgeo.summable).trans ?_
    rw [hgeo.tsum_eq]
    have hpow : (1/2:ℝ)^(h+1) ≤ 1/4 := by
      calc
        _ ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by norm_num
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hpow hm]

/-- Heights approaching the norm suffice, even if the norm is not attained. -/
def Approach (h : ℕ) (g : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y : ℝ, 3 ≤ y ∧ M - ε ≤ ∑' n, term h g y n

theorem mass_of_approach (hh : 2 ≤ h) (hm : 0 ≤ M) (hg : CoeffBound h g M) (hz : g 0 = 0)
    (ha : Approach h g M) : MassBound h g M := by
  unfold MassBound
  by_contra! hbad
  obtain ⟨y,hy,he⟩ := ha _ (half_pos (sub_pos.mpr hbad))
  linarith only [hbad,he,(series_bound hh hm hg hz hy).2]

theorem tail_of_approach (hh : 2 ≤ h) (hm : 0 ≤ M) (hg : CoeffBound h g M) (hz : g 0 = 0)
    (ha : Approach h g M) (hc : 0 < c) (check : 4 * firstSum h g < c * ((h:ℝ)+1)^(h-1))
    (hn : h < n) (hP : c * (n:ℝ)^(2*h-1) + g n ≤ P n) :
    c/2 * (n:ℝ)^(2*h-1) ≤ P n :=
  tail hh hc hg (mass_of_approach hh hm hg hz ha) check hn hP

#print axioms exponential_tail
#print axioms term_at_optimal
#print axioms coeff_of_term_bound
#print axioms term_tail
#print axioms series_bound
#print axioms mass_of_approach
#print axioms tail_of_approach
end Sharpness.Cusp
