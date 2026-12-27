import Sharpness.Asym

/-! Integer shell coefficients written in the basis U^(h-i) V^i, where
U and V are nonnegative series on even and odd powers. All analytic inputs
and the finite coefficient comparisons are parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Sharpness.Packing.Asym

variable {d h m : ℕ} {M : ℕ → ℕ → ℝ} {P E : ℕ → ℝ}
variable {c A H b : ℝ}

/-- M i j is the multiplicity of shell j in the i-th basis series. -/
structure ShellRows (h : ℕ) (M : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ i ≤ h, ∀ j, 0 ≤ M i j
  low : ∀ i ≤ h, ∀ j, j < i → M i j = 0
  parity : ∀ i ≤ h, ∀ j, i % 2 ≠ j % 2 → M i j = 0

def evaluate (h : ℕ) (M : ℕ → ℕ → ℝ) (X : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (h+1), X i * M i j

structure Baseline (m h : ℕ) (M : ℕ → ℕ → ℝ)
    (P E : ℕ → ℝ) (c A : ℝ) : Prop where
  start : 0 < m
  zero : P 0 = 1
  gap : ∀ j : ℕ, 0 < j → j < 2*m → P j = 0
  odd : ∀ j : ℕ, j % 2 = 1 → P j = 0
  lower : ∀ j : ℕ, m ≤ j → c * (j:ℝ)^(2*h-1) ≤ P (2*j)
  upper : ∀ j : ℕ, m ≤ j → evaluate h M E (2*j) ≤ A * (j:ℝ)^(2*h-1)

structure Correction (m h : ℕ) (E X : ℕ → ℝ) (c A b H : ℝ) : Prop where
  weight : 0 < b
  budget : 0 ≤ H
  buffer : H*A < b*c
  low : ∀ i ≤ h, i < 2*m → X i = 0
  odd : ∀ i ≤ h, i % 2 = 1 → 0 ≤ X i
  even : ∀ i ≤ h, i % 2 = 0 → 0 ≤ X i + H*E i

def side (h : ℕ) (M : ℕ → ℕ → ℝ) (P X : ℕ → ℝ) (b : ℝ) (j : ℕ) :=
  b * P j + evaluate h M X j

variable {X Y : ℕ → ℝ}

theorem signs (rows : ShellRows h M) (base : Baseline m h M P E c A)
    (corr : Correction m h E X c A b H) :
    side h M P X b 0 = b ∧
    (∀ j, 0 < j → j < 2*m → side h M P X b j = 0) ∧
    ∀ j, 0 ≤ side h M P X b j := by
  have low : ∀ j, j < 2*m → evaluate h M X j = 0 := by
    intro j hj
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rcases lt_or_ge j i with hji|hij
    · rw [rows.low i hi' j hji,mul_zero]
    · rw [corr.low i hi' (by omega),zero_mul]
  have hz := base.start
  refine ⟨by rw [side,base.zero,low _ (by omega),mul_one,add_zero],?_,?_⟩
  · intro j hj hu
    rw [side,base.gap j hj hu,low j hu,mul_zero,add_zero]
  intro j
  by_cases hj : j < 2*m
  · rw [side,low j hj,add_zero]
    by_cases hj' : j = 0
    · rw [hj',base.zero,mul_one]
      exact corr.weight.le
    rw [base.gap j (by omega) hj,mul_zero]
  by_cases ho : j % 2 = 1
  · rw [side,base.odd j ho,mul_zero,zero_add]
    refine Finset.sum_nonneg ?_
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases h : i % 2 = 1
    · exact mul_nonneg (corr.odd i hi' h) (rows.nonneg i hi' j)
    rw [rows.parity i hi' j (by omega),mul_zero]
  obtain ⟨n,rfl⟩ : ∃ n, j = 2*n := ⟨j/2,by omega⟩
  have hn : m ≤ n := by omega
  have hsum : 0 ≤ evaluate h M X (2*n) + H * evaluate h M E (2*n) := by
    rw [evaluate,evaluate,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_nonneg ?_
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← mul_assoc,← add_mul]
    by_cases h : i % 2 = 0
    · exact mul_nonneg (corr.even i hi' h) (rows.nonneg i hi' _)
    rw [rows.parity i hi' (2*n) (by omega),mul_zero]
  have h₁ := mul_le_mul_of_nonneg_left (base.lower n hn) corr.weight.le
  have h₂ := mul_le_mul_of_nonneg_left (base.upper n hn) corr.budget
  have h₃ := mul_le_mul_of_nonneg_right corr.buffer.le
    (show 0 ≤ (n:ℝ)^(2*h-1) by positivity)
  unfold side
  linarith only [hsum,h₁,h₂,h₃]

theorem strict_of_rows {p : ℕ → Space d} {H' b' r : ℝ} (hr : 0 < r)
    (hz : p 0 = 0) (hs : ∀ j, 2*m ≤ j → r ≤ ‖p j‖)
    (rows : ShellRows h M) (base : Baseline m h M P E c A)
    (left : Correction m h E X c A b H) (right : Correction m h E Y c A b' H')
    (larger : b < b')
    (law : Formula (side h M P X b) (side h M P Y b') p p) :
    1 < LP d r := by
  obtain ⟨hl,hg,hn⟩ := signs rows base left
  obtain ⟨hr',_,hn'⟩ := signs rows base right
  have ht := law.lower hr hz hz (by rw [hl];exact left.weight)
    (fun j _ => hn j) (fun j _ => hn' j) (by
      intro j hj hne
      exact hs j (le_of_not_gt fun hu => hne (hg j (Nat.pos_of_ne_zero hj) hu)))
  rw [hl,hr'] at ht
  exact ((one_lt_div left.weight).mpr larger).trans_le ht

#print axioms signs
#print axioms strict_of_rows
end Sharpness.Packing.Asym
