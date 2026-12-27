import Sharpness.MinResidue

/-! Positivity of the omitted coefficient without compositional inversion. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Sharpness.Minimum
open PowerSeries
open scoped ComplexOrder
local notation "P" => PowerSeries ℂ

def NN (f : P) := ∀ n, 0 ≤ coeff n f

theorem nn_mul {f g : P} (hf : NN f) (hg : NN g) : NN (f*g) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

theorem nn_pow {f : P} (hf : NN f) (n : ℕ) : NN (f^n) := by
  induction n with
  | zero =>
    intro i
    rw [pow_zero,coeff_one]
    split <;> simp
  | succ i h => rw [pow_succ]; exact nn_mul h hf

theorem drop_scalar {n : ℕ} (hn : n ≠ 0) {x : ℂ} (h : 0 ≤ (n:ℂ)*x) : 0 ≤ x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [Complex.nonneg_iff,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,add_zero] at h ⊢
  exact ⟨nonneg_of_mul_nonneg_right h.1 hn',
    (mul_eq_zero.mp h.2.symm |>.resolve_left hn'.ne').symm⟩

theorem nn_inverse {V E : P} (hv : eul V = (1-E)*V)
    (hu : constantCoeff V = 1) (hE : NN (1-E)) (he : constantCoeff E = 1) :
    NN V := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn,coeff_zero_eq_constantCoeff,hu]; exact zero_le_one
    apply drop_scalar hn
    rw [← eul_coeff,hv,coeff_mul]
    refine Finset.sum_nonneg ?_
    rintro ⟨i,j⟩ hij
    have hij' : i+j=n := Finset.mem_antidiagonal.mp hij
    by_cases hi : i = 0
    · simp [hi,coeff_zero_eq_constantCoeff,he]
    exact mul_nonneg (hE i) (ih j (by omega))

theorem positive_product {f g : P} (hf : NN f) (hg : NN g)
    (hu : constantCoeff g = 1) {s : ℕ} (hs : 0 < coeff s f) :
    0 < coeff s (f*g) := by
  rw [coeff_mul]
  refine Finset.sum_pos' (fun p _ => mul_nonneg (hf _) (hg _)) ⟨(s,0),?_,?_⟩
  · simp
  · simpa [coeff_zero_eq_constantCoeff,hu] using hs

theorem flat_mul {W : P} {s : ℕ} (h : ∀ n : ℕ, 0 < n → n ≤ s → coeff n W = 0)
    (g : P) : coeff s (W*g) = coeff 0 W * coeff s g := by
  rw [coeff_mul,Finset.sum_eq_single (0,s)]
  · rintro ⟨i,j⟩ hp hn
    have ht : i+j=s := Finset.mem_antidiagonal.mp hp
    have hi : 0 < i := by
      by_contra! h0
      exact hn (Prod.ext (by dsimp; omega) (by dsimp;omega))
    simp [h i hi (by omega)]
  · simp

theorem gap_value {W : P} {s : ℕ} (h : ∀ n : ℕ, 0 < n → n ≤ s → coeff n W = 0)
    (h0 : coeff 0 W = 1) (F V : P) (m a : ℕ) :
    coeff s (J F V m s a W) = -(m:ℂ) * coeff s (eul F * (F^a * V^s)) := by
  have hh : ∀ n : ℕ, 0 < n → n ≤ s → coeff n (eul W) = 0 := by
    intro n hn hns
    rw [eul_coeff,h n hn hns,mul_zero]
  have he : J F V m s a W =
      eul W * (F * F^a * V^s) - (m:P) * (W * (eul F * (F^a * V^s))) := by
    unfold J
    ring
  rw [he,map_sub,flat_mul hh,eul_coeff,coeff_natCast_mul,flat_mul h,h0]
  simp

theorem no_gap {F A E V : P} (ha : eul A = E*A) (hav : A*V = X)
    (hv : eul V = (1-E)*V) (hu : constantCoeff V = 1)
    (hE : NN (1-E)) (he : constantCoeff E = 1)
    (hf : ∀ n : ℕ, 0 < coeff n F) (hf0 : constantCoeff F = 1)
    {m : ℕ} (hm : 0 < m) {W : P}
    (hw : W ∈ Submodule.span ℂ (Set.range
      (fun i : Fin (m/3+1) => F^(m-3*i.val)*A^i.val)))
    (h0 : coeff 0 W = 1)
    (gap : ∀ n : ℕ, 0 < n → n ≤ m/3+1 → coeff n W = 0) : False := by
  have hz := vanish_span ha hav hv hw
  rw [gap_value gap h0] at hz
  have nF : NN F := fun i => (hf i).le
  have nD : NN (eul F) := fun i => by
    rw [eul_coeff]
    exact mul_nonneg (Nat.cast_nonneg _) (nF i)
  have ne : 0 < coeff (m/3+1) (eul F) := by
    rw [eul_coeff]
    exact mul_pos (by exact_mod_cast (Nat.succ_pos (m/3))) (hf _)
  have hp := positive_product nD
    (nn_mul (nn_pow nF (3*(m/3+1)-m-1)) (nn_pow (nn_inverse hv hu hE he) (m/3+1)))
    (by simp [hf0,hu]) ne
  exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hm.ne')) hp.ne' hz

#print axioms nn_inverse
#print axioms positive_product
#print axioms gap_value
#print axioms no_gap
end Sharpness.Minimum
