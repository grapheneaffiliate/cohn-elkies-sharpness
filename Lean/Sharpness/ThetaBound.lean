import Sharpness.MinModular

/-!
# Divisor sums and a uniform coefficient estimate for powers of E₄

The real power series is mapped to the actual complex q-expansion.
The majorant is valid for every positive index and every positive power.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Sharpness.ThetaBound
open Finset PowerSeries UpperHalfPlane ModularForm EisensteinSeries

private theorem reciprocal_sum (j : ℕ) :
    (∑ d ∈ Icc 1 j, ((d:ℝ)^3)⁻¹) ≤ 2 - 2 / ((j:ℝ)+1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    refine (add_le_add_left ih _).trans ?_
    have hj : 0 ≤ (j:ℝ) := by positivity
    field_simp
    nlinarith only [hj, sq_nonneg (j:ℝ)]

/-- A finite divisor-sum estimate, including the value at zero. -/
theorem sigma_three (j : ℕ) :
    (ArithmeticFunction.sigma 3 j : ℝ) ≤ 2 * (j:ℝ)^3 := by
  rw [ArithmeticFunction.sigma_apply, ← Nat.sum_div_divisors j (fun k => k^3)]
  push_cast
  have hsub : j.divisors ⊆ Icc 1 j := by
    intro d hd
    obtain ⟨hdv,hj⟩ := Nat.mem_divisors.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hdv⟩
  calc
    _ = (j:ℝ)^3 * ∑ d ∈ j.divisors, ((d:ℝ)^3)⁻¹ := by
      rw [Finset.mul_sum]
      refine sum_congr rfl ?_
      intro d hd
      have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd', div_pow, div_eq_mul_inv]
    _ ≤ (j:ℝ)^3 * ∑ d ∈ Icc 1 j, ((d:ℝ)^3)⁻¹ :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
    _ ≤ (j:ℝ)^3 * 2 :=
      mul_le_mul_of_nonneg_left ((reciprocal_sum j).trans (sub_le_self _ (by positivity)))
        (by positivity)
    _ = _ := mul_comm _ _

/-- Convolution bound for any normed ring. Only coefficients through j enter. -/
theorem pow_prefix {R : Type*} [NormedRing R] {F : PowerSeries R} {j n : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ k ≤ j, ‖F.coeff k‖ ≤ M) (hn : 0 < n) :
    ∀ k ≤ j, ‖(F^n).coeff k‖ ≤ M^n * ((j:ℝ)+1)^(n-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      simpa using hf
    have hn' := Nat.pos_of_ne_zero hz
    intro k hk
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (k+1), M^n * ((j:ℝ)+1)^(n-1) * M := by
        refine sum_le_sum ?_
        intro i hi
        have hij := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hk
        have hsub := (Nat.sub_le k i).trans hk
        exact (norm_mul_le _ _).trans (mul_le_mul (ih hn' i hij) (hf _ hsub)
          (norm_nonneg _) (by positivity))
      _ = ((k:ℝ)+1) * (M^n * ((j:ℝ)+1)^(n-1) * M) := by simp
      _ ≤ ((j:ℝ)+1) * (M^n * ((j:ℝ)+1)^(n-1) * M) := by gcongr
      _ = _ := by
        have hp : ((j:ℝ)+1)^n = ((j:ℝ)+1)^(n-1) * ((j:ℝ)+1) := by
          rw [← pow_succ, Nat.sub_add_cancel hn']
        rw [Nat.succ_sub_one, hp, pow_succ]
        ring

def e4 : PowerSeries ℝ :=
  PowerSeries.mk (fun j => if j = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 j : ℝ))

theorem e4_map : PowerSeries.map Complex.ofRealHom e4 = qExpansion 1 E₄ := by
  ext i
  rw [PowerSeries.coeff_map, e4, coeff_mk, Minimum.e4_coeff]
  split <;> simp

theorem e4_prefix {j : ℕ} (hj : 0 < j) :
    ∀ k ≤ j, ‖e4.coeff k‖ ≤ 480 * (j:ℝ)^3 := by
  intro k hk
  rw [e4, coeff_mk, Real.norm_eq_abs]
  split
  · have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have h3 : (1:ℝ)^3 ≤ (j:ℝ)^3 := pow_le_pow_left₀ zero_le_one h1 _
    rw [abs_one]
    linarith
  · rw [abs_of_nonneg (by positivity)]
    have hkj : (k:ℝ) ≤ j := by exact_mod_cast hk
    have h := (sigma_three k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hkj 3) (by norm_num))
    linarith

/-- Uniform envelope for the real convolution power. -/
theorem e4_power {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    |(e4^n).coeff j| ≤ 960^n * (j:ℝ)^(4*n-1) := by
  rw [← Real.norm_eq_abs]
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  calc
    _ ≤ (480 * (j:ℝ)^3)^n * ((j:ℝ)+1)^(n-1) :=
      pow_prefix (by positivity) (e4_prefix hj) hn _ le_rfl
    _ ≤ (480 * (j:ℝ)^3)^n * (2*(j:ℝ))^(n-1) := by
      gcongr
      linarith
    _ = (480^n * 2^(n-1)) * (j:ℝ)^(4*n-1) := by
      rw [mul_pow, mul_pow, ← pow_mul, show 4*n-1 = 3*n+(n-1) by omega, pow_add]
      ring
    _ ≤ (480^n * 2^n) * (j:ℝ)^(4*n-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le n 1)) (by positivity))
        (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- The same estimate directly on Mathlib's level-one E₄ q-expansion. -/
theorem e4_qExpansion_power {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    ‖((qExpansion 1 E₄)^n).coeff j‖ ≤ 960^n * (j:ℝ)^(4*n-1) := by
  rw [← e4_map, ← map_pow, PowerSeries.coeff_map]
  simpa using e4_power hn hj

theorem e4_form_power {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    ‖(qExpansion 1 (E₄.pow n)).coeff j‖ ≤ 960^n * (j:ℝ)^(4*n-1) := by
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  exact e4_qExpansion_power hn hj

theorem even_majorant {n j : ℕ} (hn : 0 < n) (hj : 0 < j) {x : ℝ}
    (h : x ≤ 4^n * (e4^n).coeff j) :
    x ≤ 3840^n * (j:ℝ)^(4*n-1) := by
  refine h.trans ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (e4_power hn hj)) (by positivity)).trans_eq ?_)
  rw [← mul_assoc, ← mul_pow]
  norm_num

theorem e4_witness : ((e4 ^ 2).coeff 1) = 480 := by
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,e4]

#print axioms e4_form_power
#print axioms even_majorant
#print axioms e4_witness
#print axioms sigma_three
#print axioms pow_prefix
#print axioms e4_map
#print axioms e4_prefix
#print axioms e4_power
#print axioms e4_qExpansion_power
end Sharpness.ThetaBound
