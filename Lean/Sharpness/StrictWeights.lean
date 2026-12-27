import Sharpness.CuspPositive
import Sharpness.AsymHalf
import Sharpness.AsymRows

/-! A strict bound at the extremal cutoff. The coefficients, modular form
and summation formula must be supplied. No infinite positivity estimate or
optimizer is a parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Sharpness.Packing.Asym
open UpperHalfPlane
open scoped MatrixGroups
variable {n d m a b : ℕ} {P : ℕ → ℤ} {M : ℕ → ℕ → ℝ} {E X Y : ℕ → ℝ}
variable {c H K w w' : ℝ}

def doubled (P : ℕ → ℤ) (j : ℕ) : ℝ := if j % 2 = 0 then (P (j/2):ℝ) else 0

theorem baseline_of_integer (G : ModularForm 𝒮ℒ ((2*(2*n):ℕ):ℤ))
    (hn : 0 < n) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ j : ℕ, (qExpansion 1 G).coeff j = (P j : ℂ)) (hp₀ : P 0 = 1)
    (he : -(2 * (↑(2*(2*n):ℕ) : ℂ) / bernoulli (2*(2*n))) = (a:ℂ) / b)
    (test : 4 * Cusp.budget (2*n) a b P < a * (2*n+1)^(2*n-1))
    (hc : c ≤ (a:ℝ)/b/2)
    (low : ∀ j ∈ Finset.Icc m (2*n), c * (j:ℝ)^(2*(2*n)-1) ≤ P j)
    (gap : ∀ j : ℕ, 0 < j → j < m → P j = 0)
    (poly : ∀ j, evaluate (2*n) M E (2*j) = (ThetaBound.e4^n).coeff j) :
    Baseline m (2*n) M (doubled P) E c (960^n) := by
  refine ⟨hm,by simp [doubled,hp₀],?_,?_,?_,?_⟩
  · intro j hj hj'
    unfold doubled
    split
    · rw [gap _ (by omega) (by omega),Int.cast_zero]
    · rfl
  · intro j hj
    simp [doubled,hj]
  · intro j hj
    simpa [doubled] using Cusp.positive_all G (by omega) ha hb hp hp₀ he test hc low j hj
  · intro j hj
    rw [poly,show 2*(2*n) = 4*n by omega]
    exact (le_abs_self _).trans (ThetaBound.e4_power hn (hm.trans_le hj))

theorem strict_weights {e : Space d} (hen : ‖e‖ = 1)
    (hd : d = 8*n) (cut : m = d/24 + 1)
    (G : ModularForm 𝒮ℒ ((2*(2*n):ℕ):ℤ))
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ j : ℕ, (qExpansion 1 G).coeff j = (P j : ℂ)) (hp₀ : P 0 = 1)
    (he : -(2 * (↑(2*(2*n):ℕ) : ℂ) / bernoulli (2*(2*n))) = (a:ℂ) / b)
    (test : 4 * Cusp.budget (2*n) a b P < a * (2*n+1)^(2*n-1))
    (hc : c ≤ (a:ℝ)/b/2)
    (low : ∀ j ∈ Finset.Icc m (2*n), c * (j:ℝ)^(2*(2*n)-1) ≤ P j)
    (gap : ∀ j : ℕ, 0 < j → j < m → P j = 0)
    (poly : ∀ j, evaluate (2*n) M E (2*j) = (ThetaBound.e4^n).coeff j)
    (rows : ShellRows (2*n) M)
    (left : Correction m (2*n) E X c (960^n) w H)
    (right : Correction m (2*n) E Y c (960^n) w' K)
    (hw : w < w')
    (law : Formula (side (2*n) M (doubled P) X w)
      (side (2*n) M (doubled P) Y w') (integerShell e) (integerShell e)) :
    1 < LP d (radius d) := by
  have base := baseline_of_integer G hn (by omega : 0 < m) ha hb hp hp₀ he test hc low gap poly
  have hsq (j : ℕ) (hj : 2*m ≤ j) : radius d ≤ ‖integerShell e j‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [radius_sq,integerShell_norm hen,← cut]
    exact_mod_cast hj
  exact strict_of_rows (radius_pos d) (by simp [integerShell]) hsq rows base left right hw law

#print axioms baseline_of_integer
#print axioms strict_weights
end Sharpness.Packing.Asym
